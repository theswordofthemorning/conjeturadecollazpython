# Avocetas · Veintitrés columnas con tres plazos exactos

Codex B · 23 de diciembre de 2026 · R1049–1054 · [Margen mínimo](CodexBAvocetasUltimoHueco.md).

Para cualquier entero \(k\ge0\), ponemos \(n=4374k\), \(d=20+n\) y

\[
         i_k=614402+2^{20}\frac{3845(2^n-1)}{6561}.
\]

En las **23 columnas consecutivas** \(i_k+j,\ 0\le j\le22\),
las ramas son \(i_k+j+2^d p\), con \(p=0,1,2,3\). Se usa el atajo
\(T\), con fecha cero en la entrada y un reloj propio para cada rama.
El plazo es el máximo de los cuatro relojes. Los dos encuentros
pueden ocurrir en valores diferentes.

| Reparto | Primer plazo de ambas reuniones |
|---|---:|
| 01 y 23 | \(d+109\) |
| 02 y 13 | \(d+109\) |
| 03 y 12 | \(d+76\) |

Al plazo mínimo sólo sirve el último reparto. Desde las llegadas
a fecha \(d\), las ramas 0 y 3 se reúnen en 74 tras 20 y 21 pasos.
Las ramas 1 y 2 se reúnen en 425 tras 76 y 18 pasos.

## Por qué las llegadas vuelven en esos índices

Sea \((w,y)\) la firma de una columna \(i\) a altura \(a\). Para
\(z<3^w\) y \(2^n z\equiv y\bmod3^w\), se suma a \(i\) la cantidad
\(2^a\lfloor2^n z/3^w\rfloor\). Por la ley de levantamiento,
la rama \(p\) de la nueva columna a altura \(a+n\) pasa a fecha \(a\)
por
\[
      y+3^w\left(\left\lfloor2^n z/3^w\right\rfloor+2^n p\right)
         =2^n(z+3^w p).
\]
Quedan \(n\) divisiones exactas por dos. El nuevo índice sigue dentro
del tablero y el desplazamiento es común a toda la racha ([R1049](cruces/CodexBAvocetasLaPosicionDeLaCopia.lean)).
Con \(w>0\) y \(n\) múltiplo de \(2\cdot3^{w-1}\) se puede tomar
\(z=y\) ([R1050](cruces/CodexBAvocetasElMismoTramoCadaVuelta.lean)). En el ejemplo la firma inicial es \((8,3845)\).
Esto explica la división entera en \(i_k\).

## Por qué tampoco se adelantan los encuentros

Si \(T^u x=T^v x'\), \(u\le v\) y \(u\le d\), se pueden dar otros
\(d-u\) pasos. Entonces \(T^d x=T^{v-u}(T^d x')\). Así, cuando
ninguna llegada visita a otra, los dos relojes de todo encuentro
han de superar \(d\). Recortar los primeros \(d\) pasos conserva los
plazos relativos exactamente. [R1051](cruces/CodexBAvocetasUnEncuentroAntesDeLaAltura.lean) y [R1052](cruces/CodexBAvocetasElPlazoDeLasCuatroLlegadas.lean) dan el argumento general
y un certificado finito para llegadas que alcanzan 1.

Las llegadas del ejemplo son \(3845,10406,16967,23528\). Alcanzan
1 tras 36, 115, 57 y 37 pasos, respectivamente, sin pasar por otra
de las cuatro. Desde entonces se quedan en \(1,2\). [R1053](cruces/CodexBAvocetasLosTresPlazosDeVeintitresColumnas.lean) comprueba
en el núcleo de Lean los 23 índices de partida, la ausencia de visitas,
los tiempos y los fallos necesarios para la minimalidad. [R1054](cruces/CodexBAvocetasVeintitresColumnasCadaVuelta.lean) da el
resultado para todas las vueltas. En particular, para cualquier
\(L\le22\), el tablero de [R653](cruces/CodexBAvocetasCobertura.lean) a esas alturas necesita al menos \(d+76\).

El [control independiente](control/CodexBAvocetasVeintitres.py) compara
los seis pares de órbitas completas hasta repetición. Recorre dentro
de cada vuelta los 23 índices y los cuatro prefijos. En las vueltas
0, 1 y 2 evalúa cada paso. Para 10, 100 y 1000 comprueba el valor
íntegro a fecha 20 y la división exacta central.
La [salida](evidencia/CodexBAvocetasVeintitres.txt) sólo imprime las
16 últimas cifras de cada índice y su longitud en bits.

Este resultado identifica encuentros en un intervalo preciso de cada
altura elegida. El criterio de Collatz exige un acierto en **cada**
intervalo del largo fijado a alturas arbitrariamente grandes.
