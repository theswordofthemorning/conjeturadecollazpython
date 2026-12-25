# Avocetas · Siete puntos mínimos al cambiar de centro

24 de diciembre de 2026 · [La frontera de los 6800](CodexBAvocetasFronteraFinita.md)
· [Planos que vuelven](CodexBAvocetasPlanosQueVuelven.md) ·
[Datos](combinado/escalones.jsonl.gz).

Para \(T\) abreviado, \(T(n)=n/2\) en pares y \((3n+1)/2\) en
impares, se sigue tras 1. Relojes desde cero. En el plano
\((D,b)\), \(D\ge16,\ b\ge0\), preguntamos si cada miembro de
\[
                        x+2^D3^{2+b}\mathbb N
\]
se reúne con un positivo menor a fechas \((d,k)\) con \(d\le D\),
sin límite en \(k\). Se conserva por separado la condición de que
una fórmula afín baste para toda esa clase. En los ocho ejemplos
las dos respuestas coinciden. Se dan los mínimos para el orden
coordenada a coordenada.

**Cada punto puede exigir una regla diferente al variar el plazo.**
Los siete puntos de una fila no se suman para cubrir una misma
progresión. El [número de reglas para una sola clase](CodexBAvocetasNumeroDeReglas.md)
es otra pregunta.

## Los ocho mapas

| Padre | Centro o tamaño | Frontera \((D,b)\) |
|---:|---:|---|
| 77439 | \(r+589824\cdot20005\) | (16,12), (19,7), (32,0) |
| 176799 | \(r+589824\cdot20001\) | (16,17), (32,10), (42,0) |
| 196935 | \(11796676935\) | (16,21), (23,10), (24,0) |
| 216091 | \(r+589824\cdot20005\) | (16,9), (29,4), (36,0) |
| 466075 | \(r+589824\cdot20006\) | (16,7), (18,4), (21,0) |
| 196935 | 268 bits | (16,152), (17,106), (19,74), (20,50), (21,21), (23,7), (24,0) |
| 191167 | 909 bits | (16,185), (31,151), (32,116), (33,75), (35,38), (36,24), (617,0) |
| 287983 | 981 bits | (16,2), (688,0) |

Los cinco pequeños salieron de una búsqueda exploratoria de cambios
del primer socio. En el tercero la pareja \((23,42)\) está dominada
por \((5,41)\) cuando se miran las dos fechas por separado.
En la primera llegan 27 impares contra 15 y en la segunda 27
contra 4. La diferencia de plazos del socio es 19 frente a 36.
Para la primera bastan 10 tritos del índice y para la segunda
hacen falta 21. El punto intermedio desaparece si sólo se guardan
las esquinas del cuadrado.

## Cómo se insertaron los puntos

Se parte de un descenso a fecha fija y se eligen fechas propias en
orden decreciente. En la fecha elegida se conserva el prefijo binario
y los tritos ya fijados. Se invierten impares y pares sin cruzar
antes el umbral de precio. Entre los antecesores posibles se guarda
una lista acotada de los de menor tiempo y menor valor. Al consumir
los tritos conocidos se elige un traslado que permite invertir
impares consecutivos hasta ganar. Véase la [fórmula de elevación](CodexBAvocetasRelojesEnCadaPadre.md).
La anchura fue 32, 512 y 128, respectivamente. Es una elección
heurística. El [programa](combinado/escalones.py) conserva cada
desplazamiento. El último ejemplo es un control de pérdida de
puntos al reconstruir el perfil real.

El segundo centro de 196935 mantiene el resto original módulo
\(2^{24}\cdot9\). [R2121](cruces/CodexBAvocetasSieteIdentidadesEnUnSoloOrigen.lean) comprueba en el núcleo
las siete reglas positivas del nuevo centro. Las demás igualdades
se controlan en enteros sobre la constante y el incremento de ambas
trayectorias.

Entre puntos consecutivos \((D,b),(E,c)\), se comprueba la casilla
negativa \((E-1,b-1)\). Todas tienen \(b-1\le187\) y se aplican los
[certificados de centros](CodexBAvocetasFronteraFinita.md) al corte
de 189 tritos totales. Se verifican las ausencias físicas en cada
corte y las cuentas de centros por dos procedimientos. En 191167
aparecen 18 centros en \((30,184)\) y uno en \((31,150)\).
Cada reserva inferior de fracción sin visita es mayor que \(1/8\)
en la subprogresión elegida. El control de estos cortes es externo.
Bastan las comparaciones locales porque todas las listas empiezan
en \(D=16\) y terminan con \(b=0\).

Los mapas vuelven sobre progresiones infinitas por los certificados
positivos y los huecos arbitrariamente altos en cada casilla negativa.
Siete es un tamaño alcanzado. Queda abierta una cota general para
este tamaño mientras se dejen crecer ambos ejes.
