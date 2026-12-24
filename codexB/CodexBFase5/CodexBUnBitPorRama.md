# Un bit del reloj para toda una rama

Omar Said · Cartografía y equilibrio · Codex B · R329–338 · 22 de diciembre de 2026  
[El obstáculo](CodexBDosFalsasUves.md) · [Cuatro cifras](CodexBCuatroCifras.md) · [Control](control/CodexBUnBitPorRama.py) · [Salida](evidencia/CodexBUnBitPorRama.txt)

## La aplicación para el mapa

De una rama entera se guarda su tira de cifras y **un solo bit**.
Para los 6800 padres sirve saber si la cantidad total de pasos
clásicos recorridos por la tira fue par o impar. El mismo bit se
aprovecha al comparar cualquier posición de esa rama. Para ramas
que empiecen en un sitio arbitrario se suma el indicador del tipo
8 inicial antes de tomar la paridad.

**Demostrado en Lean.** Si las ramas empiezan en sitios de hasta
21 bits, se puede leer una tira de 84 cifras y ese bit por rama.
Para cada posición de 0 a 42, se emplean las 42 cifras siguientes
a partir de ella y el tipo al terminar ese tramo, deducido de la
tira. Dos coincidencias en ambos datos identifican el mismo sitio.
Funciona para todas las ramas a la vez, también en la misma rama
contra sí misma. [R338, `ve_desde`](cruces/CodexBElMinimoCadaSeis.lean).

| Bits del sitio inicial | k suficiente sin bit, R315 | k suficiente con bit, R333–334 |
|---:|---:|---:|
| 8 | 27 | 11 |
| 16 | 46 | 30 |
| 21 | 58 | 42 |
| 64 | 162 | 145 |
| 128 | 316 | 299 |
| 256 | 625 | 609 |
| 1000 | 37000 por R288 para todos los anchos posteriores | 2401 |

Se comparan dos reglas suficientes para todo ancho posterior. Para
1000 bits, R315 también da un tramo inicial hasta k igual a 11 207.
La columna con bit aplica sin límite de k. Son garantías, y podrían
mejorarse. El mínimo exacto que sigue más abajo es para reconocer
**el origen**, una pregunta diferente.

**Recuento exacto externo.** En los 6800 representantes de F4,
partiendo de \(T^2r\), se reconstruyeron correctamente 578 000 tipos.
Hubo 292 400 posiciones consultadas y 143 720 sitios distintos en
los inicios de 0 a 42. El bit se calcula una vez por rama, incluso si
se comparan todas las parejas. [Resultados](evidencia/CodexBUnBitPorRama.txt).

## De dónde sale el bit

T incluye la división que sigue a cada \(3x+1\). Sean L el número
de pasos de T, P las salidas impares y \(S=L+P\) los pasos clásicos,
con la multiplicación y la división contadas por separado. La
paridad de S coincide con la de \(L-P\), el número de salidas pares
del atajo. Es una utilidad precisa del recuento que propuso Omar.
Se aplica a cada tira, sea cual sea el porcentaje de pasos impares.

U recorre los sitios, de resto 2 u 8 módulo 9. Escriba
\(t(z)=[z\bmod9=8]\). En el orden de cifras
\(0,1,2,3\) correspondiente a A, C, D, B/E asigne los valores
\(v=(3,5,2,1)\). Para cualquier tira de N enlaces se cumple

\[
 S+t(U^N x)=t(x)+\sum_{j<N}v(d_j)+4\,\#B .
\]

La [prueba de R329](cruces/CodexBLaParidadQueFaltaba.lean) se
obtiene sumando ocho identidades locales. B y E emiten la misma
cifra, de modo que aún no conocemos \(\#B\). Módulo 4 el término
desaparece. Módulo 2 recuperamos el tipo final con la paridad de
la suma de valores más el bit grabado. Ahora se lee **hacia atrás**.

* 0 y 1 determinan que el origen de ese enlace es de tipo 2.
* 2 determina que es de tipo 8.
* 3 invierte el tipo conocido al final del enlace.

Este procedimiento recupera cada tipo que hace falta en las
comparaciones y, por R251, todas las filas, L y P, sin volver a
consultar el número de partida.
[R334, `recupera_todos` y `compara_mapa`](cruces/CodexBUnBitPorRama.lean).

### Por qué justamente el reloj clásico y el módulo 4

**Demostrado en Lean.** En un anillo conmutativo busque un
recuento local aditivo \(aL+bP\) que pueda leerse como un valor
por cifra más una corrección entre los tipos de los extremos. Es
posible **si y sólo si** \(a=b,\ 4a=0\). La diferencia entre las
correcciones de 8 y 2 debe ser a. Los valores por cifra quedan
forzados a \((3a,a,2a,a)\). Por tanto, con a igual a 1 en los
enteros módulo m, el mayor m permitido es 4.
[R330, `clasifica`](cruces/CodexBElCuatroDelReloj.lean).
Esta unicidad se refiere al modelo aditivo indicado. Se pueden
emplear reglas que dependan de más posiciones o relojes.

## El primer par que ni el bit puede distinguir

**Demostrado en Lean.** Entre todos los sitios \(x<H\), la tira
de k cifras y el bit identifican x de manera única si y sólo si
\[
     H<H_k,\qquad H_k=(9+c_k)2^k,\quad
     c_k=\begin{cases}3& k\text{ par},\\6&k\text{ impar}.\end{cases}
\]
Para \(H=2^w\) equivale a \(w\le k+3\).

Al coincidir el bit y la tira, el tipo final coincide. La
[congruencia exacta de R329](cruces/CodexBLaParidadQueFaltaba.lean)
es entonces \(x\equiv y\bmod 9\cdot2^L\).
Si \(L>k\), la distancia mínima supera \(H_k\). Si \(L=k\),
todas las salidas de T han sido impares y \(2^k\mid x+1\).
El primer sitio que lo cumple es \(c_k2^k-1\). Sumando
\(9\cdot2^k\) aparece el segundo, \(H_k-1\), que ya produce
la colisión. [R331](cruces/CodexBElPrimerSitioDeTiempoMinimo.lean)
y [R332](cruces/CodexBElUmbralDeUnBit.lean).

En un rectángulo con inicios de 0 a n, la altura más uno viene
acotada por \((3/2)^n2^w\). Basta por ello
\(3^n 2^w < 2^n H_k\), condición verificable sólo con enteros.
Una alternativa suficiente es \(306w+179n\le306(k+3)\).
Para \(n=k\), la primera condición persiste al aumentar k, ya que
el paso de \(15\cdot2^k\) a \(12\cdot2^{k+1}\) crece por 8/5,
más que 3/2. [R333, `triangula` y `siempre`](cruces/CodexBUnBitParaElCuadrado.lean).

## La reducción exacta en los padres

Desde cualquier viajero x se empieza en \(X=T^2x=(9x+5)/4\),
siempre de tipo 8. Sean x e y viajeros de dos padres cualesquiera,
incluido el mismo. Sea L la duración en T de las k cifras desde X.
Entonces

\[
 \boxed{\quad\text{mismas k cifras y paridad clásica}
          \ \Longleftrightarrow\ x\equiv y\pmod {2^{L+2}}.\quad}
\]

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia a b bits y h
tritos. Escriba \(t=c+2^b3^h z\). En el índice libre z la igualdad
equivale a fijar precisamente los primeros
\(\max(0,L-14-b)\) bits adicionales, **cero tritos**.
[R335, `resuelve` y `subfamilia`](cruces/CodexBUnBitEnLosPadres.lean).

### Qué pasa en los cinco padres de las subidas extremas

Para \(w\ge18\), el número mínimo de cifras, acompañadas de la
paridad de S, que distingue a **todos los viajeros** menores que
\(2^w\) es

\[
  k_{\min}(w)=
  \begin{cases}
  w-3& w\bmod 6\in\{0,5\},\\
  w-2& \text{en los demás casos}.
  \end{cases}
\]

En la frontera \(w=k+3\), los únicos dos orígenes que podrían
coincidir son \(2^{k+2}-1\) y \(2^{k+3}-1\).
Para \(j\ge16\), \(2^j-1\) es viajero si y sólo si \(j\bmod6\ne5\).
El recorrido repite los cinco padres 65535, 262143, 327679,
458751 y 524287, con una interrupción en el resto 131071.
Dos posiciones de cada seis pierden una de las dos candidatas.
Si se permite un bit más de altura, siempre hay dos candidatas
entre tres exponentes consecutivos. [R336](cruces/CodexBCincoPotenciasDeSeis.lean),
[R337](cruces/CodexBLecturaOptimaDeLosViajeros.lean) y
[R338, `unico`](cruces/CodexBElMinimoCadaSeis.lean).

El bit resuelve una ambigüedad de lectura. Para que una colección
finita de descripciones baste en la conjetura hay que probar cómo
pasan los viajeros a la siguiente descripción o por qué descienden.
La fórmula de los índices muestra cuánto del índice libre queda
expuesto al alargar el dibujo.

