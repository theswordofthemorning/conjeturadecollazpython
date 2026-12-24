# Avocetas · Dos parejas fijas y un intervalo exacto

Codex B · 23 de diciembre de 2026 · R923–932 · [Registro](CodexBAvocetasIndice.md).

## Qué se comprueba

Sean \(w\ge0,\ D=3^w\). Para cada \(1\le r\le2D\) se toman

\[
        4(r+jD)-1,\qquad 0\le j\le3 .
\]

En esta variante de [R653](CodexBAvocetasParidad.md) las parejas son siempre
\(0,1\) y \(2,3\). Cada rama dispone de su propio reloj entero entre 0 y
\(q\). Se usa \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares,
sin parar en 1. Dos ramas se reúnen si alcanzan el mismo entero, cada
una a su hora. El plazo común \(q\) puede depender de \(w\).

**Existe un plazo que resuelve todas las columnas si y sólo si todo entero
positivo menor que \(20D\) llega a 1.** La equivalencia vale para cada
altura por separado, incluida \(w=0\). Se obtiene así un control finito
para cada \(w,q\). La existencia de plazos a alturas sin cota sigue abierta.

## Por qué funciona

Para cualquier bit \(f\) constante en trayectorias que se reúnen,
[R923](cruces/CodexBAvocetasUnaFilaConDosEscalas.lean) define en los positivos

\[
 h(r)=f(6r-1)=f(4r-1),\qquad h(2r)=h(3r),\qquad h(1)=f(1).
\]

Si \(h\) es constante en \([1,N]\), entonces \(f(x)=f(1)\) para
\(0<x<4N\). Se usa inducción fuerte. Un par se reduce a la mitad,
un impar \(1\bmod4\) mayor que 1 baja en dos pasos y los de resto 3
se leen directamente en \(h\). La recíproca usa \(4r-1\).

Basta exigir \(h(r)=h(r+D)\) para \(1\le r\le2D\) para recuperar
**todos** los positivos menores que \(12D\). En efecto, cada índice de
\([1,3D]\) se puede leer en el único representante par \(2y\) de su
resto en \([1,2D]\). Al pasar de \(2y\) a \(3y\) se gana un factor 3
de divisibilidad hasta llegar a \(D\). Después de \(w\) repeticiones
sólo quedan múltiplos de \(D\), todos con igual bit. Véanse [R924](cruces/CodexBAvocetasUnPeriodoEntreTresPisos.lean) y
[R925](cruces/CodexBAvocetasDosRamasRecuperanDocePisos.lean). Las dos parejas extienden los inicios de las comparaciones a
\([1,4D]\) y por tanto la constancia hasta \(5D\). Para la dirección
de vuelta se toma un máximo finito de tiempos. En el sentido directo se
elige \(f\) como la marca de llegar a 1. [R926](cruces/CodexBAvocetasDosComparacionesFijas.lean) y [R927](cruces/CodexBAvocetasElAmarreHastaVeinteVecesD.lean) contienen el
verificador y ambas direcciones en Lean.

## Cómo seguir una excepción

Escríbase \(\delta_D(x)=h(x)\mathbin{\mathrm{XOR}}h(x+D)\).
Según [R928](cruces/CodexBAvocetasDosHijasOTresSinSaltarAltura.lean) y [R929](cruces/CodexBAvocetasCincoReglasParaSeguirUnFallo.lean), su valor es la suma módulo dos de las diferencias
de la tabla aplicables a la paridad de \(x\), ahora a distancia \(3D\).
La cuarta columna cuenta los factores 3 que garantiza cada paso.

| Regla | Entrada | Nuevo índice | Ganancia |
|---|---|---|---|
| 0 | impar | \(x\) | 0 |
| 1 | par | \(x+D\) | 0 |
| 2 | par | \(3x/2\) | 1 |
| 3 | par | \(3x/2+3D\) | 1 |
| 4 | impar | \(3(x+D)/2\) | 1 |

La igualdad sale cancelando los términos repetidos con \(h(2y)=h(3y)\).
De una diferencia activa sale al menos una hija activa. Las hijas
permanecen en los dos pisos de la altura siguiente. Para la marca de 1,
**el fallo de Collatz equivale a una cadena infinita de este tipo**.
En cada paso las dos ramas correspondientes de la primera pareja nunca
se reúnen, a ningún plazo. Lo demuestra [R930](cruces/CodexBAvocetasUnaCadenaEnCadaAltura.lean).

Si tras \(n\) pasos hubo \(p\) ganancias, entonces \(3^p\mid X_n\)
por [R931](cruces/CodexBAvocetasContarLasGananciasDeTritos.lean). Tras un paso sin ganancia el índice es impar. Por eso [R932](cruces/CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.lean)
da una disyunción excluyente. O se termina repitiendo la regla 0 en un
mismo índice impar o, para cada \(k\), todos los índices suficientemente
tardíos son múltiplos de \(3^k\).

[Qué se repite al volver un bloque](CodexBAvocetasVueltas.md) ·
[Qué filas proceden del atajo](CodexBAvocetasSiete.md).
