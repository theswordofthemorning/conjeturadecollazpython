# Ampliar todas las primeras parejas

Codex B · Fase 5 · R380–384 y R393–394 · 23 de diciembre de 2026

**Demostrado en Lean**. Un solo entero puede reproducir, a una escala
mayor, el calendario entero de un mapa finito de paridades. Se conservan
las posiciones de las primeras parejas y también los anchos en que no hay
ninguna pareja. La longitud solicitada se fija antes de elegir el entero.

## Cómo leer el mapa

Usamos \(T(x)=x/2\) para par y \(T(x)=(3x+1)/2\) para impar.
Seguimos iterando después de 1. Para una palabra binaria \(s\) y
un ancho \(K\), se comparan los segmentos de \(K\) letras que empiezan
en \(0,\ldots,K\). La primera pareja minimiza la segunda posición \(j\).
Su primera posición \(i\) es única, porque dos posibles posiciones
anteriores ya se habrían encontrado entre sí. La palabra puede venir
de cualquier origen, incluido \(s_i=T^i(y)\bmod 2\).

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia a \(b\) bits y \(h\)
tritos, con \(t=c+2^b3^h n\). Escribimos \(a=P_r(c)\), \(D=16+b\).
Los primeros \(D\) bits de paridad ya están decididos. Fijamos una
escala \(L\ge 2D+4\), un ancho final \(H\ge L\) y una orientación
\(u\in\{0,1\}\). Por cada letra \(s_i\) escribimos un bloque de \(L\)
posiciones, en este orden.

1. Los \(D\) bits de paridad de \(a\).
2. La letra \(u\).
3. La letra \(1-u\) repetida \(L-D-2\) veces.
4. La letra \(s_i\).

Para reproducir las primeras \(2H\) posiciones hay exactamente un
residuo de \(n\) módulo \(2^{2H-D}\). La subfamilia nueva queda a
\(2H-16\) bits y los mismos \(h\) tritos por debajo del padre.

## Qué se conserva

Para **todo** \(L\le K\le H\), la primera pareja de la copia es
\((Li,Lj)\) si y solo si \((i,j)\) es la primera pareja de la
palabra origen con ancho \(\lfloor K/L\rfloor\). Los anchos limpios
se transportan con la misma división. Si la palabra proviene de un
viajero, un estreno en la copia requiere que \(L\mid K\) y que haya
un estreno en el origen a ancho \(K/L\).

La razón está en la posición \(D\) del bloque. Si dos inicios tienen
distinta fase módulo \(L\), al comparar un bloque completo una de
esas marcas cae sobre el fondo opuesto de la otra palabra. Una
igualdad larga fuerza la misma fase. Al bajar de escala se leen
las últimas letras. Al subir se puede empezar en la fase cero.
La minimalidad de \(j\) fuerza esa misma fase para la primera pareja.

La fecha de ruptura se obtiene también para parejas que nunca son
primeras. Si las palabras que empiezan en \(i,j\) coinciden en
exactamente \(m\) letras y \((j+m+1)L\le 2H\), para \(i\le j\) y
cada fase \(0\le v<L\) se tiene

\[
 v_2\left(T^{jL+v}x-T^{iL+v}x\right)=L(m+1)-1-v.
\]

Los enteros de esta resta son diferentes. Para dos fases distintas
la valoración es menor que \(L\) si se pueden leer \(L\) letras
completas desde ambos inicios.

## Hasta dónde llega

Para \(L\ge 3D+6\), si la palabra original procede de un viaje con
\(T^i y=T^j y\), \(i<j\), toda copia \(0<x<2^h\) cumple

\[
 306(2H)<306h+485jL.
\]

Aquí \(h\) en la desigualdad es una cota de altura binaria, distinta
del número de tritos fijados. En particular, con \(L,y\) fijos y
una repetición verdadera en \(y\), el tamaño binario de \(x\)
necesariamente aumenta al ampliar el horizonte. El cuantificador
«para cada corte existe una copia» deja abierta la cuestión de un
único viajero que realice el mapa infinito cuando el origen no repite.

## Fuentes locales

- [R380](cruces/CodexBLaFaseDeLaCopia.lean), [R381](cruces/CodexBCadaBloqueLeeUnaLetra.lean) y [R382](cruces/CodexBAmpliarTodasLasPrimerasParejas.lean) prueban la regla de escala.
- [R383](cruces/CodexBElZoomHastaCualquierCorte.lean) y [R384](cruces/CodexBAmpliacionEnCadaSubfamilia.lean) realizan la copia.
- [R393](cruces/CodexBAmpliarTodosLosRelojes.lean) y [R394](cruces/CodexBHastaDondeCabeUnaCopia.lean) miden la ruptura y el coste.

Aplicaciones en [cuatro cambios](CodexBCuatroEsOptimo.md) y
[las dos orientaciones de la red](CodexBSubidaYBajada.md).
