# De las uniones de la red de 45 a cinco letras

Codex B · Fase 5 · R180–190 · 22 de diciembre de 2026  
[Inicio](README.md) · [Dos cortes](CodexBDosCortes.md) · [Regresos a D](CodexBRegresosAD.md) · [Programa](control/CodexBCincoLetras.py) · [Resultados](evidencia/CodexBCincoLetras.txt)

## R180–181 · Qué puntos pueden ser la primera unión de un viajero

Se usa \(T(x)=x/2\) para x par y \(T(x)=(3x+1)/2\) para x impar, continuando después de 1. Escribo W para los viajeros de los 6800 padres. Una unión es un valor tomado por `punta` en la [red funcional](cruces/CodexBUnaSalida.lean). En la afirmación 514, [Vicuñas](../../depuracion/revision20261210/SITIOS_DE_UNION.md) identifica como **sitios** los enteros con dos predecesores coprimos con tres. Son los restos 2 y 8 módulo 9. El siguiente sitio de la órbita se alcanza en uno a cuatro pasos de T.

**Demostrado en Lean.** El conjunto de uniones es
\[
 \{z: z\bmod9\in\{2,8\}\}\ \cup\ \{z\in W:3\nmid z\}\
 \cup\ \{z:z\bmod9=5,\ (2z-1)/3\in W\}.
\]
La prueba primero permite todo T(W) como tercer conjunto y luego separa lo que ya se incluyó. Un sitio puede ser unión de otro viajero aunque el sucesor de la red funcional del viajero actual pase de largo.
[Imagen](cruces/CodexBTodasLasUniones.lean) · [Fórmula por restos](cruces/CodexBPlanoDeLasUniones.lean).

El período espacial mínimo es \(M=589824=2^{16}3^2\). El algoritmo de Euclides reduce cualquier período común propio al caso de un divisor de M. Los pares \(91,295003\) y \(2,196610\) descartan \(M/2\) y \(M/3\). [Prueba](cruces/CodexBPeriodoDelPlano.lean).

**Recuento exacto en Python.** Se compararon ambas descripciones sobre tres períodos, pues al avanzar por T las progresiones impares tienen paso \(3M/2\). Por período hay 131072 sitios y 2720 puntos adicionales de cada una de las otras dos partes. Son 136512 posiciones, fracción \(237/1024\).

## R182–183 · Leer los relojes con dos letras consecutivas

Sea U el primer regreso positivo de un sitio a los sitios. Si \(x\bmod9=2\), la letra de x es A cuando \(4\nmid x\), B cuando \(x\equiv4\bmod8\) y C cuando \(8\mid x\). Para \(x\bmod9=8\) es D cuando \(4\nmid x\) y E en otro caso. El **tipo** de la letra es 2 u 8 según el resto.

En la tabla, para cada \(t\ge0\),
\[
                 U(g+9\cdot2^L t)=y+9\cdot3^P t .
\]
L es el reloj de pasos de T y P cuenta las salidas impares.

| Letra de x | Tipo de Ux | g | L | P | y |
|:--:|--:|--:|--:|--:|--:|
| A | 2 | 2 | 2 | 1 | 2 |
| A | 8 | 11 | 1 | 1 | 17 |
| B | 8 | 20 | 3 | 1 | 8 |
| C | 2 | 56 | 4 | 1 | 11 |
| C | 8 | 128 | 4 | 0 | 8 |
| D | 2 | 26 | 2 | 1 | 20 |
| D | 8 | 17 | 1 | 1 | 26 |
| E | 2 | 8 | 2 | 0 | 2 |

[Definiciones](cruces/CodexBCincoLetras.lean) · [Ocho progresiones](cruces/CodexBOchoFilas.lean) · [Regreso y entrada común](cruces/CodexBRetornoDeLetras.lean).

Todo viajero \(w=P_r(t)=r+589824t\) entra en D en la fecha dos por
\[
                T^2w=(9w+5)/4=T^2r+2^{14}3^4t .
\]
Por tanto la raíz, los 6800 padres y sus subfamilias admiten el mismo origen de lectura de los dos relojes.

## R184–186 · Qué queda fijado al leer un dibujo

Un dibujo de n enlaces incluye \(n+1\) letras. Su tiempo total L está entre n y \(4n\), y su peso total P es a lo sumo n. Si dos sitios lo comparten, son congruentes módulo \(9\cdot2^L\). Para asegurar que lo comparten basta congruencia módulo \(9\cdot2^{L+3}\). Los tres bits de margen permiten leer la última letra. Basta fijar en el índice de un padre \(\max(0,L+3-14)\) bits y cero tritos alrededor del viajero elegido. [Comparación de dos sitios](cruces/CodexBComparaDosSitios.lean) · [Palabras](cruces/CodexBPalabrasDeCincoLetras.lean).

Una palabra finita es posible exactamente cuando después de B viene un tipo 8 y después de E viene un tipo 2 en todas las posiciones que tienen sucesor. Cada palabra posible se realiza en infinitos sitios. Se construye de derecha a izquierda a partir de la tabla, ajustando en cada paso el resto ternario de la llegada. [Realización en Lean](cruces/CodexBAlfabetoCompleto.lean).

Para cada letra final hay cuatro elecciones de origen. Se graba A como 0, C como 1, D como 2 y B o E como 3. La letra de destino distingue las dos opciones del último dígito. La última letra del dibujo completo se escribe aparte con cinco valores. Se obtienen exactamente \(5\cdot4^n\) dibujos, numerados desde cero sin huecos. [Código y prueba](cruces/CodexBCincoPorCuatro.lean).

## R187–188 · Qué significa aquí el mínimo de cinco

Se pide a una letra revelar el tipo de sitio y a cada pareja consecutiva el tiempo y el peso del enlace. Incluso permitiendo elegir la letra mirando el número entero, son necesarias cinco.

Al alternar los tipos \(2,8,2,8,2\) y dejar fija la última A se producen \(3\cdot2\cdot3\cdot2=36\) secuencias distintas de pares de relojes. Con a colores para tipo 2 y b para tipo 8 se dispondría de \(a^3b^2\) palabras. Si \(a+b\le4\) el máximo es 32. [Las 36 posibilidades](cruces/CodexBTreintaYSeisDibujos.lean) · [Mínimo](cruces/CodexBCincoEsElMinimo.lean). Al liberar la letra final se obtienen 108 palabras con esos mismos 36 relojes. El mínimo se refiere precisamente al formato solicitado.

Dos sitios distintos que coincidan hasta el enlace n se separan por lo menos \(9\cdot2^L\). Por tanto coincidir en toda la lectura equivale a ser el mismo sitio. Si se permiten desfases independientes, coincidir en las colas infinitas equivale a la igualdad identitaria. Para un positivo cualquiera se puede usar la entrada \(T^2(\pi x)\), donde \(\pi x\) es el viajero elegido por la red de 45. [Los dos sentidos y la entrada](cruces/CodexBMismoViajeEnCincoLetras.lean).

## R189–190 · La hipótesis exacta para prolongar por inducción

Fijar \(b\) entre 0 y 4 y \(K=5\cdot4^b\). En un mismo viaje se pide que, desde alguna fecha N, cuando dos lecturas de \(b+1\) letras empiezan con distancia entre 1 y K y coinciden, coincidan también en la letra siguiente. Ésta es la condición `Estable`.

En K+1 posiciones aparece una pareja igual. Por inducción se corre la comparación una posición cada vez, con la misma distancia. Las colas iguales dan el mismo sitio y un periodo de U de longitud \(d\le K\). Una vuelta real de U consume a lo sumo \(2d\) pasos de T por la cota del peso. Para \(b\le4\) son a lo sumo 2560 pasos. [La exclusión ya comprobada hasta 3645](cruces/CodexBOchentaYUnEnlaces.lean) fuerza la llegada a 1. A la inversa, cuando se llega a 1 la lectura termina repitiendo el sitio 2.

[Inducción](cruces/CodexBInduccionEnCincoLetras.lean) · [Equivalencia exacta](cruces/CodexBCincoPosiciones.lean). En particular, si hubiera una excepción, para cada uno de esos cinco tamaños habría una **misma** pareja de dibujos con última letra diferente y una **misma** distancia positiva hasta K que reaparecerían arbitrariamente tarde en ese único viaje. Para todos los tamaños sin límite, la existencia de esas bifurcaciones equivale a la inyectividad del viaje por U. [Prueba](cruces/CodexBDosLetrasQueVuelven.lean).

La condición incluye el futuro de ese viaje. La finitud del alfabeto por sí sola deja abierta esa parte.

Se reproduce el control con `python3 -IB control/CodexBCincoLetras.py`. Comprueba las filas sobre un período M de orígenes, construye un testigo y otro desplazado por cada dibujo hasta seis enlaces y contrasta la numeración completa.

