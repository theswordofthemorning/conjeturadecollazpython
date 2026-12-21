# Leonas · Diferencia de pesos en cualquier fecha y cuenta en Lean

[Vecino](VECINO.md) · [Cuatro pruebas de altura](ALTURA.md) ·
[Versión y axiomas](evidencia/inversaAxiomas.txt)

Trabajamos en los positivos con \(T(x)=x/2\) en los pares,
\(T(x)=(3x+1)/2\) en los impares. Se sigue tras 1.
El peso \(w_j(x)\) cuenta impares en las entradas de índice
\(0,\ldots,j-1\). Un mínimo es el menor entero positivo de su
clase por reunión de trayectorias, admitiendo tiempos diferentes.
Así, un mínimo mayor que 1 carece de socio positivo menor y
recíprocamente.

## F4-160. Una condición sin fecha máxima

Si \(x>1\) es mínimo, \(y>0,\ j>0,\ 18l\le17j\) y
\(T^l y=T^j x\), entonces
\[
        w_j(x)\ \ge\
        w_l(y)+\left\lfloor\frac{4961(j-l)}{7863}\right\rfloor+1. \tag{1}
\]
El visitante \(y\) no necesita ser menor ni haber llegado por
primera vez. La conclusión sólo exige las hipótesis indicadas.
Para \(l=0\) se recupera el corte de peso conocido.

**Prueba.** Poner \(B=201326592,\ h=j-l,\ p=w_l(y),\ w=w_j(x)\).
Por definición \(y\ge x\). Se usa la cota elemental inferior del
visitante y la [cota del mínimo](../zorro20261213/cruce20261218/lean/PendienteFina.lean)
de la fase 3. En el punto de encuentro,
\[
  \frac{3^p x}{2^l}\le\frac{3^p y}{2^l}\le T^j x
       \le \frac{3^w x}{2^j}(1+1/B)^j .
\]
Como \(0<h,\ j\le18h\), se tiene
\[
  3^p2^h\le 3^w(1+1/B)^{18h}.
\]
La comparación exacta
\[
      3^{4961}(B+1)^{18\cdot7863}<2^{7863}B^{18\cdot7863}
\]
implica (1) al elevar a la potencia \(7863\). El factor 19 ya
falla en esta comparación con el mismo \(B\) y la misma pendiente.
Esto limita ese argumento numérico.
[PendienteInversa](lean/PendienteInversa.lean) prueba (1) y
comprueba el margen con `decide +kernel`.

## F4-161. Tres cifras que se pueden recuperar de la palabra

Conservar los datos de [F4-113](VECINO.md), incluido el vecino
hasta 68. En la fecha 68 iniciar en \((n,z)=(0,0)\) un registro
de \(Z=T^j x\bmod3^n\). Si el bit de \(Z\) es \(i\), pasar a
\[
  n'=\min(3,n+i),\qquad z'=(3^i z+i)(3^{n'}+1)/2 \bmod 3^{n'} .
\]
La división por dos se aplica al par \(3^{n'}+1\).
Desde \(n=3\) se comprueba en cada fecha, incluida 389, la
condición (1) para un visitante conocido por el resto \(z\).

En [RutasInversas](lean/RutasInversas.lean) hay 27 pares \(l,u\).
El núcleo verifica \(T^l u=z,\ p=w_l(u)\le3,\ l\le16\) para todos.
Para \(Z=z+27k>0\), sirve \(y=u+2^l3^{3-p}k\). Es positivo porque
llega a \(Z>0\), y su palabra queda fija. El resto 0 se puede
tratar con \(u=0\). Como \(j\ge68\) siempre se cumple la restricción
sobre \(l\). De (1) resulta un límite inferior para \(w_j(x)\).
La elección busca la mayor ganancia \(3^p/2^l\). Para la prueba
basta la validez de cada ruta.

[RestoInverso](lean/RestoInverso.lean) lleva el registro y
[LecturaInversa](lean/LecturaInversa.lean) comprueba que todo mínimo
conserva la ficha de signo y satisface cada corte. En la progresión
\[
             x=r+2^{16}at,\qquad r,t\ge0,\quad a\ge1\text{ impar},
\]
todos los datos leídos hasta \(16+n\) permanecen iguales al añadir a
\(t\) un múltiplo de \(2^n\). Las dos clases hijas permutan los dos
bits en cada avance. [RamasInversas](lean/RamasInversas.lean)
identifica la suma final de las casillas admitidas con el recuento
hacia atrás desde la ficha del origen.

## F4-162. Lo que cuenta el núcleo

En [OrdenInverso](lean/OrdenInverso.lean) se prueba la igualdad
entre la recurrencia y la representación con cifras en base
\(2^{374}\). Cada cifra guarda la cuenta para un peso. La nueva
restricción borra las cifras por debajo del umbral. Las otras
operaciones son las ya justificadas en [F4-113](VECINO.md).
[FondoInverso](lean/FondoInverso.lean) trata las 321 bifurcaciones
últimas. [CapaInversa](lean/CapaInversa.lean) trata las 52 primeras.

[ExtremoInverso](lean/ExtremoInverso.lean) comprueba con
`decide +kernel` que, para los 17 pesos iniciales y ambos estados
de resto, el máximo del filtro es el siguiente entero, alcanzado
en peso 16 y resto 2.

```text
9446321818788618025011328098188176750168571089160500945317376086828972748908298031485461963448608052028263
```

[MedioInverso](lean/MedioInverso.lean) prueba la conclusión para
cada \(r,a\). Si \(U(r,a)\) cuenta los restos de \(t\bmod2^{373}\)
que contienen algún \(x>1\) sin socio menor,
\[
       10^{12}U(r,a)<490992\cdot2^{373}.
\]
Entre los 6800 padres, \(a=9\). Se verifica además la comparación
de `pendientePor` con el máximo entero. Así cada padre tiene más
del **99,9999509 %** de sus casillas con socio garantizado para
cada miembro. El corte es una longitud de lectura. No obliga a
que la trayectoria haya llegado a 1 a esa fecha.

El [contraste en Python](control/cuentaInversa.py) reconstruye las
27 rutas por niveles inversos y suma multiplicidades hacia delante
para ambos estados iniciales de resto en peso 16. Se guardan los
[dos resultados](evidencia/tresInversa.csv). Desde la carpeta de
fase 4 ejecutar `bash control/comprobarInversa.sh cuenta formal`.
Para `formal` se usa el mismo `LEAN_PATH` de [Vecino](VECINO.md).
Se copian los fuentes a un temporal, se compilan los once módulos
de enlace y los diez nuevos, y se contrastan versión y axiomas.
La versión de [diez cifras](ALTURA.md) incluye pruebas laterales
adicionales y tiene su propio contraste externo.
