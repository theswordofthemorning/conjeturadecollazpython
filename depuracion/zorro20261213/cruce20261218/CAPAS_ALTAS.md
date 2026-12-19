# El primer desacuerdo en la capa superior

[Bloque fijo](BLOQUES.md) · [Lista creciente](LISTAS.md) · [Salón de Omar](SALON.md)

Poner \(k=\lfloor\log_2 u\rfloor\) para \(u>0\) y usar \(h,n,B\)
de [Listas](LISTAS.md). En cada escala h se eligen enteros \(D,L\)
con \(D<n,\ L>0,\ L3^D\le2^n\). Para \(h>0\) se exige además
\(L3^{D+1}\le2^n\). La tabla `amplia` usa
\(D=\max(0,\lfloor n/4\rfloor-1)\), \(L=3^D\).

El bloque reúne las formas

\[
 3^a u+b,\qquad 0\le a\le D,\quad 0\le b<L3^a.
\]

Al pasar del parámetro \(2u+e\), \(e=0,1\), a u aplicando un paso
de T, el nuevo desplazamiento sale de \(3^a e+b\).
Si es par se divide en dos y queda dentro. Si es impar, escribir
\(3^a e+b=2j+1\). Se sube un nivel con desplazamiento \(3j+2\)
y se sigue dentro salvo que ya se estuviera en el nivel D.
Por ello toda salida está entre las formas

\[
 y=3^{D+1}u+3j+2,\qquad
 j<L3^D,\quad 2j+1<(L+1)3^D.
\]

[UltimaCapa](lean/UltimaCapa.lean) · [TablaCapas](lean/TablaCapas.lean).
[El control por ambos bits](control/particulas.py) recorrió todos
los \(0\le D\le8,\ 1\le L\le7\), aun sin exigir tamaño de escala.
De 826.392 hijos, 275.548 salieron. Para cada bloque se contrastó
también la igualdad de los conjuntos de j. [Salida](evidencia/particulas.txt).

## Qué ocurre cuando cambia la escala

Para una propiedad F que se conserva bajo T desde M, llamar cambio en u
a que alguna forma de \(A_{2n}\) tenga un color distinto del de u.
Para \(k\ge2\), el número de cambios con \(0\le u<2^{k+1}\) satisface

\[
 n\cdot\#\{\text{cambios}\}\le(M+2L_0)2^{k+1},
 \qquad L_0=32+2^{40}2^{5200}.
\]

Se usa el prefijo \(n^4\le k/2\) para la cota de un solo estado y
se retiran antes los orígenes menores que \(M2^{n^4}\). Esta
desigualdad da densidad cero. En las fechas de salto de h se gana
más, pues hay una sola octava \(k+1=2^{10000(h+1)}\) por h y su
coste en suma de \(1/u\) es \(O(2^{-h})\).

Por eso exigir F en el bloque completo tiene la misma densidad que F
y se pueden retirar los cambios debidos al salto de h con peso finito.
Cuando la densidad es estrictamente intermedia, las pérdidas del bloque
de u al de \(2u+e\) tienen peso infinito por [el argumento de los
bloques](BLOQUES.md). Descontadas las excepciones, se pierden por la
capa D. Véanse [CapasMoviles](lean/CapasMoviles.lean),
[PrecioCapas](lean/PrecioCapas.lean), [SaltosCapas](lean/SaltosCapas.lean)
e [HijoSuperior](lean/HijoSuperior.lean).

## Qué falta probar

[PrimeraCapa](lean/PrimeraCapa.lean) define `Prueba R u j` para la
tabla R. Reúne las restricciones sobre j y las condiciones de observación.
En el corte k todas las formas del bloque coinciden con u sobre toda
la progresión binaria de u con exponentes iguales. La forma y queda
lejos de cada una de ellas y carece de uve temprana con ellas en los
dos relojes. Se incluyen los perfiles de las formas de la lista,
el plazo mínimo, a lo sumo dos estados y el acuerdo entre certificados
y relojes libres. La definición no usa F.

`Cerro R F u` exige además F en todo el bloque, la partición exacta de
la lista por F y alguna salida j con `Prueba` en la que F falla.
La suma pesa una vez cada u aunque haya varias salidas.

- Para la marca de un padre \(a+wt,\ a>1\), retirarlo equivale a la
  finitud de \(\sum 1/u\) en `Cerro`. Se obtiene también la equivalencia
  para la marca complementaria.
- En la versión universal se suma sobre los u con algún j que cumpla
  `Prueba` y tal que u e y permanezcan en componentes diferentes.
  La finitud equivale a Collatz para todos los positivos.
- Para la marca de visita por T a un objetivo fijo \(a>8,\ 3\nmid a\)
  ambas orientaciones de `Cerro` tienen peso infinito. Esto incluye
  cualquier objetivo fijado de \(212383+589824t\).

Son los teoremas `retiro`, `contrario`, `universal`, `visita` y
`piloto` de [RetiroCapas](lean/RetiroCapas.lean). La discrepancia
permanente sigue siendo la condición sin resolver.
