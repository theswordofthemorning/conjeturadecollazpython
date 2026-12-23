# R53 · Los 6800 padres se leen con 39 patrones

Codex B · [Inicio](README.md) · [Período por padre](CodexBPeriodoPropio.md) · [Lector](control/CodexBPatrones.py)

[R54 demuestra que 39 es el mínimo exacto](CodexBMinimoDePatrones.md).

**Para leer el padre 327679 completo basta el 111.** Se suma 47945975647
al índice de cada viajero. Se obtiene exactamente la misma respuesta a
la pregunta de si es el menor en su componente de la [red de 14 y 28](CodexBRedCorta.md).

Es una identidad entre decisiones. Que dos viajeros ocupen posiciones
correspondientes no permite afirmar que se encuentren entre sí. Cuando
el veredicto es de descarte, cada uno tiene su propio compañero menor.
Para trasladar una prueba de llegada a 1 haría falta demostrar otra relación.

## La pizarra de Omar

Escribimos \(P_r(t)=r+589824t\). En esta tabla la flecha afirma que a los
14 pasos de T, el viajero de la izquierda alcanza la V del de la derecha,
\(V(y)=3y+1\). Por tanto se tacha el de la derecha como candidato a
menor contraejemplo a Collatz. Cada línea vale para todo \(n\ge0\).

| Menor, a 14 bits de su padre | V alcanzada | Candidato tachado, a 9 tritos del suyo |
|---|:---:|---|
| \(P_{119899}(1263+2^{14}n)\) | → | \(P_{327679}(1517+3^9 n)\) |
| \(P_{91}(2^{14}n)\) | → | \(P_{111}(3^9 n)\) |

La suma sobre el primer índice de la derecha da
\(1517+3^9 n+47945975647=3^9(2435908+n)\).
Así, el primer viajero tachado de arriba corresponde al viajero
2435908 de la segunda fila, contando desde cero.
[Las dos filas en Lean](cruces/CodexBDosTachaduras.lean).

## Resultado demostrado en Lean

Sea \(m_r(t)\) el enunciado de que \(P_r(t)\) es mínimo en esta red.
Para cada uno de los 6800 padres existe un representante s en la
[lista de 39](cruces/CodexBTablaDePatrones.lean) y un único cambio
de índice módulo el período de s que cumple

\[
  \forall t\in\mathbb N,\qquad m_r(t)\ \Longleftrightarrow\ m_s(t+d).
\]

[Existencia en todo el árbol](cruces/CodexBTreintaYNueve.lean)
· [El caso 327679](cruces/CodexBPatronPropio.lean).
La [unicidad para un destino fijado](cruces/CodexBMinimoDePatrones.lean) se deduce de
[R52](cruces/CodexBPeriodoPropio.lean). Si dos cambios funcionan,
su diferencia da un período a partir de cierto índice. La periodicidad
permite llevar cualquier posición a esa cola.

| Bits de t | Tritos de t | Padres | Representantes usados |
|---:|---:|---:|---:|
| 0 | 23 | 4038 | 4 |
| 14 | 23 | 4 | 4 |
| 28 | 67 | 13 | 13 |
| 42 | 23 | 120 | 4 |
| 98 | 23 | 2625 | 14 |

El representante 111 reúne 1617 padres. En una subfamilia del padre r
de índice \(u+2^b3^k n\) se suma d al término u y se conserva el paso.
La asignación se hace una vez por padre.

## Por qué funciona

Hay [cuatro causas](cruces/CodexBCuatroDescartes.lean) que cubren
[todos los descartes](cruces/CodexBCausasDeDescarte.lean).
Para las dos últimas usamos la bifurcación

```text
  x ──prefijo──► w ──28──► b del padre 33279 ──14──► z
                                                     ▲
  a de uno de los trece ──────────28──────────────────┘
```

1. El candidato tiene una entrada de 14 o de 28.
2. El candidato sale en 14 a un punto al que otro llega en 28.
3. El candidato es x. El peso en 16 pasos del padre de a supera en
   dos al de w. El prefijo consume a lo sumo cuatro unidades de 14
   y cada una de sus piezas parte de un padre de peso 11. El prefijo
   puede estar vacío.
4. El candidato es a y existe una rama que invierte ese orden. Basta
   buscar hacia atrás desde w hasta seis unidades de 14.

[Comparación exacta](cruces/CodexBMargenDeOnce.lean) ·
[Qué significa el peso mínimo del prefijo](cruces/CodexBPrefijoDeOnce.lean).

**Las entradas se copian con tritos.** Para un viajero x del padre r
se usa \(S_r(x)=4096(3x+1)+a_{r\bmod9}\).

| Clase | 0 | 1 | 3 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|
| Ajuste a | 991 | 799 | 1279 | 1567 | 511 |

Una entrada larga desde el padre t se reconoce por la congruencia
\(S_r(x)\equiv8192+6561T^{16}(t)\pmod{3^{p_t+10}}\), donde
\(p_t\) cuenta los impares procesados al aplicar 16 veces T.
En una entrada corta se toma \(4096T^{14}(t)+a_{r\bmod9}\)
módulo \(3^{p_t+1}\), exigiendo además que t pueda emitir a esa clase.
La [prueba en ambos sentidos](cruces/CodexBMismasEntradas.lean)
incluye la [correspondencia de las clases 3 y 7](cruces/CodexBCambiaTresSiete.lean).
En el segundo descarte, sin entrada al candidato y fuera de los
cuatro padres cortos, sólo pueden intervenir [seis padres](cruces/CodexBSeisSalidas.lean).
[Transporte de esa competencia](cruces/CodexBCopiaDeLaCorta.lean).

**Las salidas se copian con bits.** Cada una de las cinco clases
módulo nueve contiene las [mismas 1360 cabeceras](cruces/CodexBCincoCopias.lean).
La congruencia en el paso 16 permite copiar [cada pieza de 14](cruces/CodexBTransportaCatorce.lean)
o [de 28](cruces/CodexBTransportaVeintiocho.lean), conservando la
cabecera del destino. Se preserva así [el recorrido completo](cruces/CodexBCopiaDelCamino.lean)
para la tercera causa. Los trece casos de la cuarta se mantienen
separados.

**Un solo desplazamiento alinea las dos condiciones.** Si r y s
comparten representante, salvo los casos triviales se resuelve

\[
\begin{aligned}
T^{16}(r)&\equiv T^{16}(s)+3^{2+p_s}d\pmod{2^{98}},\\
\lfloor S_r(r)/27\rfloor&\equiv
  \lfloor S_s(s)/27\rfloor+2^{28}d\pmod{3^{23}}.
\end{aligned}
\]

Los coeficientes son invertibles y los módulos coprimos. En los
4038 casos directos sólo importa la segunda línea. El
[ajuste en Lean](cruces/CodexBDesplazaIndice.lean) y el programa
resuelven las dos. Después se reduce d por el período de destino.

## Comprobación reproducible

Desde `codexB/CodexBFase5/` se pueden ver la primera pareja, la
correspondiente, la tabla completa de cambios y el contraste dirigido.

```sh
python3 -IB control/CodexBPatrones.py --padre 327679 --indice 1517
python3 -IB control/CodexBPatrones.py --tabla
python3 -IB control/CodexBPatrones.py
```

[Recuento exacto de los grupos y controles](evidencia/CodexBPatrones.txt).
Los 270642 contrastes en posiciones elegidas ejercitan entradas, cruces
y extremos de período. La afirmación sobre infinitos índices procede de
Lean. La fracción de descartes en esos contrastes depende de la selección.
