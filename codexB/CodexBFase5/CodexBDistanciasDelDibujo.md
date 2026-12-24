# Todas las distancias que puede ocultar un dibujo

Codex B · Fase 5 · R303–310 · 22 de diciembre de 2026  
[Triangulación de Omar](CodexBTriangulacion.md) · [Cuánto leer](CodexBTechoDeLectura.md) · [Control de distancias](control/CodexBDistanciasDelDibujo.py) · [Resultados](evidencia/CodexBDistanciasDelDibujo.txt)

## Qué parte del infinito se pudo retirar

Sea un sitio cualquier natural con resto 2 u 8 módulo 9. U salta al
siguiente sitio siguiendo T, el atajo de Collatz con división incluida.
En el dibujo se escribe 0 para A, 1 para C, 2 para D y 3 para B o E.
Llamo \(W_k(x)\) al dibujo de longitud k que empieza en x. Sigo
aplicando T incluso después de pasar por el 1.

**Demostrado en Lean.** Dados k y una diferencia entera d, hay una
prueba finita que decide si existen dos sitios positivos x e y, sin
límite de tamaño, con \(W_k(x)=W_k(y)\) e \(y-x=d\). Sólo se usan
unas congruencias y una tabla de tiempos y pesos de longitud a lo sumo
k. La tabla sirve para cualquier d. Se puede calcular también

\[
  \Delta(k)=\min\{\,|y-x|:x\ne y,\quad W_k(x)=W_k(y)\,\}.
\]

Cada dibujo se resume en dos progresiones aritméticas infinitas.
Aquí se eliminan también los dibujos individuales del cálculo de
las diferencias. Los sitios de cualquier padre o subfamilia están
incluidos. La suficiencia para realizar d deja libres los dos sitios
de partida. Imponerles dos orígenes concretos es otra cuestión.

## El criterio completo

[Teorema R310, `mapa`](cruces/CodexBTodasLasDistanciasDelDibujo.lean).
La respuesta es afirmativa si y sólo si sirve al menos una de las
tres filas. En las dos últimas se admite cambiar d por su opuesto.
Escriba \(\nu(r)=\lfloor5r/2\rfloor\).

| Situación | Prueba |
|---|---|
| Mismo tipo al salir | \(9\cdot2^k\mid d\) |
| Sólo treses y distinto tipo | \(9\mid d-6,\quad 2^{\nu(k)}\mid29d-12\) |
| Última cifra a distinta de 3, seguida de r treses | Existe un perfil de la tabla inferior con \(k=i+1+r,\ d=2^L u,\ 9\mid u,\ 2^N\mid29\cdot3^P u-b\) |

En la primera fila se dice qué diferencias admite **algún** dibujo.
Para uno dado se requiere el módulo \(9\cdot2^{L_k}\), con el
tiempo real \(L_k\). El dibujo de k pasos impares consecutivos admite
\(L_k=k\).

| a | Tipo antes de leer a | N | b |
|---|---:|---:|---:|
| 0 | 2 | \(1+\nu(r)\) | 15 |
| 1 | 2 | \(4+\nu(r)\) | 312 |
| 2 | 8 | \(1+\nu(r)\) | 15 |

Un **perfil** registra cuántos enlaces U van antes de a, su duración L
en T y el número P de impares consumidos. Se inicia en cualquiera de
los tipos 2 y 8 con ambos contadores en cero. Para cada uno de los i
enlaces se suma una fila compatible. Se conserva el tipo de llegada.

| Letra | Desde | Hasta | Suma a L | Suma a P |
|---|---:|---:|---:|---:|
| A | 2 | 2 | 2 | 1 |
| A | 2 | 8 | 1 | 1 |
| B | 2 | 8 | 3 | 1 |
| C | 2 | 2 | 4 | 1 |
| C | 2 | 8 | 4 | 0 |
| D | 8 | 2 | 2 | 1 |
| D | 8 | 8 | 1 | 1 |
| E | 8 | 2 | 2 | 0 |

[R309, `paso`](cruces/CodexBPerfilesPorFilas.lean) prueba las dos
direcciones de esta recurrencia. Siempre \(i\le L\le4i,\ 0\le P\le i\).
Para el mínimo se usa el representante de menor módulo de cada
congruencia y para la primera fila el menor múltiplo positivo.

## Por qué sólo importa la última cifra distinta de 3

En cada una de las dos progresiones de un dibujo queda fijado el tipo
final. Si los tipos difieren, se retrocede por la racha de treses.
Los tipos siguen distintos porque B y E intercambian 2 y 8. La
coordenada
\[
 D(z)=(29z-2(z\bmod9))/9
\]
satisface \(8D(Uz)=3D(z)\) en B y \(4D(Uz)=D(z)\) en E.
Por eso r treses exigen y bastan si \(2^\nu\mid D(z)\) al partir
del tipo 8, con un factor 2 más en tipo 2 si r es impar.
[R304](cruces/CodexBRelojDeLosTres.lean) y
[R305](cruces/CodexBDistanciaEntreDosRachas.lean) cubren el caso
en el que se llega al principio sin leer otra cifra.

Al llegar a una a distinta de 3 se sabe de qué tipo se partió para
esa letra. Las i filas previas coinciden. Se orienta el par para que
\(X=U^i x,\ Y=U^i y\) den respectivamente \(UX\) de tipo 2 e
\(UY\) de tipo 8. La resta de la parte afín da
\(y-x=2^L u,\ Y-X=3^P u,\ 9\mid u\).
Las ocho filas se reducen a dos fórmulas.

| a | \(UX,UY\) | Igualdad |
|---|---|---|
| 0 o 2 | \((3X+2)/4,(3Y+1)/2\) | \(29(Y-X)-15=6(D(UY)-2D(UX))\) |
| 1 | \((3X+8)/16,Y/16\) | \(29(Y-X)-312=48(3D(UY)-D(UX))\) |

Esto da la divisibilidad de la tabla. El menor de los dos tiempos
totales es exactamente \(L+N\).
[R306](cruces/CodexBLaUltimaCifraDistintaDeTres.lean) y
[R307](cruces/CodexBElPesoFirmaLaDiferencia.lean).

**Vuelta desde la fórmula.** Se realiza un dibujo con el perfil
elegido y ambas terminaciones. Su diferencia cumple la congruencia,
y dos soluciones del mismo perfil coinciden módulo \(9\cdot2^{L+N}\).
Es el máximo común divisor de los pasos de las dos progresiones.
Desplazando sus representantes se realiza la diferencia solicitada
con ambos sitios positivos. [R303](cruces/CodexBDiferenciaDeDosLecturas.lean)
y [R308](cruces/CodexBElPerfilRealizaLaDiferencia.lean). La vuelta
impide confundir una condición necesaria con una descripción exacta.

## Cálculo abreviado del mínimo

**Prueba escrita de la optimización del programa.** Para 0 o 2 ponga
\(c=0\), y para 1 ponga \(c=1\). En la última fila del criterio
\(u=9\cdot2^{3c}h\), con h impar. Queda
\[
 87\cdot3^P h\equiv5+8c\pmod{2^{1+\nu(r)}}.
\]
Para cada P y \(z=i-P\) basta el tiempo mínimo
\[
  L=P+2z+2\max(0,\lfloor(z-P)/2\rfloor)
        +[c=1,\ z=0,\ P>0].
\]
En efecto, de los z pasos de peso cero, E cuesta dos y C de 2 a 8
cuesta cuatro. Entre dos E hace falta volver a 8. Si se usan t de
esas C, se exige \(z-t\le t+P+1\). El menor t permitido es el de
la fórmula. Cuando z es positivo se pueden alternar las C con E,
terminar en E y emplear flechas de peso uno y coste uno para separar
los E sobrantes. Si hay igual cantidad de C y E se empieza en C.
Las flechas de peso uno sobrantes se colocan al principio cuando el
inicio es 8. En el caso de igualdad de C y E con t mínimo se tiene
P cero. Si z es cero y se exige terminar en 2 con P positivo, la
última flecha cuesta dos.

El perfil de i igual a \(k-1\) pasos impares, a igual a 2 y r cero
ya da \(\Delta(k)\le9\cdot2^{k-1}\) para \(k\ge1\).
Una mejora estricta exige \(2^{z+3c}|h|<2^r\). El programa usa
este descarte y la solución centrada para h.

**Recuento exacto externo.** Coincidencia con los dos cilindros por
palabra hasta k igual a 8 y con 86 348 estados de la recurrencia
completa hasta k igual a 42. Entre los 2048 primeros anchos aparecen
los casos de C a 257 y 258 entre los mínimos conservados. Las
comprobaciones incluyen recorridos directos de T hasta k igual a
11 208. [Salida reproducible](evidencia/CodexBDistanciasDelDibujo.txt).

