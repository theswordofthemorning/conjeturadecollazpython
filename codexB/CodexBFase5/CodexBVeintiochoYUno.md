# R90–91 · De cualquier padre a cualquiera antes de bajar

Codex B · 22-12-2026 · [Visitantes aislados](CodexBAislados.md) · [Seis tablas](CodexBSeisTablas.md)

**Demostrado en Lean.** Dado cualquier par ordenado de los 6800
padres, se puede tachar una subfamilia entera del primero por una
subfamilia del segundo. La órbita del mayor sigue por encima de él en
cada fecha de la reunión. Se elige libremente el orden de los padres.
Incluso se puede volver al mismo padre tantas veces como se quiera.

## La regla de 28 y 1

Sea \(M=589824=9\cdot2^{16}\), \(P_r(t)=r+Mt\). Los viajeros son
los positivos de los 6800 padres. Usamos \(T(n)=n/2\) para el par
y \(T(n)=(3n+1)/2\) para el impar, continuando después de 1.
Escribimos \(V(x)=3x+1\) y \(w_i\) para el número de entradas
impares en las primeras \(i\) aplicaciones de T.

Para cada par \(r,s\) se obtienen \(0\le u<2^{27}\),
\(0\le v<3^{17}\) tales que, para todo \(n\ge0\),

\[
 Y=P_r(u+2^{27}n),\qquad X=P_s(v+3^{17}n),\qquad 0<X<Y,
\]
\[
 w_{27}(Y)=18,\qquad T^{27}Y=V(X),\qquad T^{28}Y=TX,
 \qquad T^iY>Y\ (1\le i\le28).
\]

Partida, raíz → padre r → 27 bits. Llegada, raíz → padre s → 17
tritos. Son \(6800^2=46\,240\,000\) pares ordenados, incluidas las
6800 diagonales. A cada Y que cumple las condiciones le corresponde
**un solo X**, pues se recupera de \(T^{27}Y\). Y deja de ser
candidato a mínimo de su clase y, si hubiera un menor contraejemplo,
tampoco podría ser Y. Basta un compañero menor. No hace falta conocer
todavía su destino.

Como ejemplo de recuento directo,
\(P_{327679}(3502)=2065891327\) y \(P_{30111}(3370)=1987736991\).
En la fecha 27 el primero vale 5963210974. La reunión es en
2981605487, aún por encima de ambos. Los dos sobreviven a las
lecturas separadas de 39 y 16 de R64.

## De dónde salen los exponentes

Sea \(p=w_{16}(r)\), \(g=T^{16}r\). Entonces
\(T^{16}P_r(t)=g+3^{p+2}t\). El primer ajuste fija este valor
módulo 2048 a un residuo q y determina \(t=a\bmod 2048\).
Basta saber p y \(s\bmod9\) para elegir q. Hay 30 elecciones
de referencia, una por cada casilla de las seis filas y cinco
columnas de [OncePasosDeV](cruces/CodexBOncePasosDeV.lean).

Se exige peso \(18-p\) en las once fechas, pendiente estricta en
cada prefijo y valor final \(3s+1\bmod27\). El residuo final es
insensible a levantar q por múltiplos de 2048 cuando \(18-p\ge3\).
Si \(p=16\), los 16 pasos iniciales impares fuerzan
\(T^{16}Y\equiv2\bmod3\). Eso da el trito restante.

Con \(z=T^{27}P_r(a)\) se tiene \(T^{27}P_r(a+2048k)=z+3^{20}k\).
La segunda ecuación es
\[
 k\equiv((3s+1-z)/27)\,3^{-17}\pmod {65536}.
\]
Da \(u=a+2048k\), \(v=(z+3^{20}k-3s-1)/(3M)\). La acotación
de ambos residuos normaliza los dos índices desde n igual a cero.
El cambio de escala es \(3^{17}/2^{27}<1\) para el compañero y
\(3^{18}/2^{28}>1\) para la reunión. Para decidir el orden incluso
en la primera fila se usa la cota superior de RelojPar y se
comprueban en el núcleo las entradas de W menores que 13005.

**Optimalidad con esas condiciones.** En los padres 65535, 262143,
327679, 458751 y 524287, si \(X<Y\) son viajeros,
\(T^dY=TX\) y \(T^dY\ge Y\), entonces \(d\ge28\). Hasta la fecha
24 la altura positiva es demasiado grande. En 25 sólo cabría
peso 16, incompatible con el resto módulo 3. En 26 y 27 se salta
de quedar por debajo de Y a superar la altura de TX. El caso
\(d=0\) también se excluye por congruencia. Cambiar la fecha del
brazo de X o permitir una reunión después de bajar cambia la pregunta.

## El muro de las listas

Sea \(r_0,\ldots,r_m\) una lista finita cualquiera. Se pueden fijar
los primeros h tritos del índice inicial y realizar **la lista
completa** como sucesión de compañeros estrictamente menores.
Incluso se puede imponer que en el último ya no exista otro cruce
de este tipo.

| Condición | Debajo de \(r_0\) | Debajo de \(r_m\) |
|---|---|---|
| Lista como prefijo | \(27m\) bits, h tritos | 0 bits, \(17m+h\) tritos |
| Lista exacta | \(27m+11\) bits, h tritos | 11 bits, \(17m+h\) tritos |

La composición funciona porque el paso del índice final es impar
y el siguiente ajuste lee bits. Para detenerse se fuerza que
\(T^{16}X_m\) sea múltiplo de 2048. Sus siguientes once pasos pares
dejan el peso en 16 o menos. El ajuste ternario inicial es libre
por coprimalidad. Se obtiene \(T^{27m+1}Y=TX_m\). La desigualdad de
altura de R90 se aplica localmente en cada cruce, respecto de su
propio inicio.

**En el dibujo de los padres hay todas las flechas y todos los
ciclos imaginables. Cada viajero concreto se detiene.** Es una
consecuencia de la disminución estricta por cruce. Las listas de largo
arbitrario no certifican una órbita infinita de esta regla. El último
viajero queda por estudiar con otros argumentos. Este muro afecta a la
inferencia desde un grafo de etiquetas a una cadena de enteros positivos.

## Archivos de verificación

* [CruceVeintisiete](cruces/CodexBCruceVeintisiete.lean) demuestra
  la construcción para cualquier sufijo admisible.
  [DieciochoImpares](cruces/CodexBDieciochoImpares.lean) prueba orden y alturas.
* [DeCualquierPadreACualquiera](cruces/CodexBDeCualquierPadreACualquiera.lean)
  contiene `Cruce`, `todos`, `unico` y `tritos`.
  [VeintiochoNecesario](cruces/CodexBVeintiochoNecesario.lean) da la cota inferior.
* [CadenasDeVeintisiete](cruces/CodexBCadenasDeVeintisiete.lean)
  demuestra `realiza`, `llega`, `termina` y `fija`.
  [HastaLaUltimaV](cruces/CodexBHastaLaUltimaV.lean) da `cualquier_lista`.
* [Programa](control/CodexBVeintisiete.py) y [salida](evidencia/CodexBVeintisiete.txt).
  El programa contrasta 74 800 pares en dos filas y listas de hasta
  150 padres. La cuantificación universal viene de Lean.

```sh
python3 -IB control/CodexBVeintisiete.py --padre 327679 --indice 3502
python3 -IB control/CodexBVeintisiete.py --lista 327679 111 65535 327679 --reservar
python3 -IB control/CodexBVeintisiete.py --lista 327679 111 --tritos 11 --resto 123 --fila 2
```

`--reservar` usa el margen de tres tritos de [R92](CodexBSeisTablas.md).
`--continuar` omite la condición de parada exacta.
