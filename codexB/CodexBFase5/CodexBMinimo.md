# El primer nombre pendiente

[Inicio](README.md) · [Los dos líderes de una V](CodexBFranjasV.md) · [Componentes y J](CodexBComponentes.md)

La pregunta de Omar es si la carretera conserva algún viajero fijo.
Para seguirlo sin elegir de antemano entre fuga y ciclo, se puede
mirar el **segundo** nombre de una lista finita. El primero siempre es 1.

## Una prueba que se puede ejecutar

Sea \(N=2^k,\ k\ge2\). Se parte de un entero \(x>0\) y se miran
a lo sumo los \(N\) sitios de fechas \(0,\ldots,N-1\) de la órbita
del atajo \(T\). Se acepta si se llega a 1 sin tocar \(N\) ni superarlo.
El menor rechazado es \(M_k\). Basta probar \(x<N\).

El chequeo es finito porque, si la órbita queda por debajo de \(N\),
debe repetir. En tal caso la primera llegada a 1, de existir, ya se
habría visto. Tras llegar a 1 sólo se alternan 1 y 2.

**Demostrado en Lean.** [Verificador](lean/CodexBTestUves.lean)
y [mínimo](lean/CodexBMenorContraejemplo.lean). Para cada positivo
el rechazo equivale exactamente a
\[
    (\exists j,\ T^j x\ge N)\ \lor\ (x\text{ nunca llega a }1).
\]
El segundo miembro es una descripción matemática. No hace falta
resolverlo antes de ejecutar el chequeo.

## Dónde se ven las V clásicas

Si \(0<x<N\), basta una de estas dos señales.

* **Exterior.** La primera salida es \(P\) con \(N\le P<2N\).
  Se entra por un paso impar. El mapa clásico visita
  \((2P-1)/3\to 2P\to P\). En \(2P\) también entra \(4P\).
* **Interior.** Se alcanza, a fecha menor que \(N\), el máximo
  \(2n<N\) de un ciclo de T con \(n>1\). La V clásica está en
  \(4n\). Para certificar el ciclo basta que la primera salida de
  \(n\) sobre \(2n-1\) sea \(2n\), pues \(T(2n)=n\).

El segundo test admite que antes de entrar en el ciclo se haya
superado el techo. Las señales pueden coexistir. Si la primera falta,
la segunda detecta exactamente un ciclo distinto del trivial.
Véanse [LecturaUves](lean/CodexBLecturaUves.lean),
[TestUves.uves](lean/CodexBTestUves.lean) y
[MenorContraejemplo.minimo_V](lean/CodexBMenorContraejemplo.lean).

## Tres lecturas del mismo mínimo

1. El menor \(x\) con alguna de las dos señales.
2. El segundo de los mínimos de las componentes del grafo de T
   restringido a \([1,N-1]\), al olvidar la orientación.
   El vértice 1 está en la primera. Véase
   [MinimoCompleto.exacto](lean/CodexBMinimoCompleto.lean).
3. El primer \(x>1,\ x\bmod 6\in\{1,3\}\) que todavía no se encuentra
   en una vuelta de [J](CodexBComponentes.md) formada sólo con cimas
   inferiores a \(N\). Véase [CriterioJ.exacto](lean/CodexBCriterioJ.lean).

**Demostrado en Lean.** \(M_k\) nunca baja, y
\[
  \mathrm{Collatz}\quad\Longleftrightarrow\quad M_k\longrightarrow\infty.
\]
Si existe un menor contraejemplo \(h\), en cada escala vale
\(M_k=\min(h,A_k)\), donde \(A_k\) es el primer positivo que
alcanza al menos \(2^k\). Cada uno de los enteros menores que \(h\)
tiene una excursión máxima finita. Por ello \(M_k=h\) desde alguna
escala. Recíprocamente, cualquier valor estable es **exactamente** el
menor contraejemplo. Véanse `monotona`, `recorte`, `fija` y `criterio`
en [MenorContraejemplo](lean/CodexBMenorContraejemplo.lean).

## La meseta de 27

**Recuento exacto** con [código](control/CodexBFranjas.py) y
[tabla completa](evidencia/CodexBFranjas.csv). La longitud cuenta
nombres del camino abierto de J que nace en \(M_k\), incluido el primero.
El último todavía no dispone de su flecha. \(P\) es la primera salida
de \(M_k\) sobre el techo \(N-1\).

| k | N | \(M_k\) | P | Fecha de T | V clásica | Longitud |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 64 | 15 | 80 | 4 | 160 | 1 |
| 7 | 128 | 27 | 161 | 7 | 322 | 2 |
| 8 | 256 | 27 | 350 | 17 | 700 | 4 |
| 9 | 512 | 27 | 593 | 21 | 1186 | 5 |
| 10 | 1024 | 27 | 1079 | 36 | 2158 | 8 |
| 11 | 2048 | 27 | 2429 | 38 | 4858 | 8 |
| 12 | 4096 | 27 | 4616 | 45 | 9232 | 10 |
| 13 | 8192 | 447 | 8612 | 10 | 17224 | 2 |

Al nivel 12 los diez nombres ya están en el camino de 27.
Falta la flecha de 607 a 27. Su cima es 4616. Cuando entra esa altura
se completa [la vuelta de 27](CodexBVeintisiete.md).
En el nivel 13 el primer nombre pendiente es 447. El salto entre
niveles no presupone que se hayan mirado todos los techos intermedios.

En Lean se reproduce la columna del mínimo con

```lean
import CodexBMenorContraejemplo
#eval ((List.range 15).map (·+2)).map CodexBMenorContraejemplo.M
-- [3, 3, 7, 15, 15, 27, 27, 27, 27, 27, 27, 447, 447, 703, 703]
```

La ejecución muestra por qué importa la duración infinita de una
meseta. En estas seis escalas incluso vuelven juntos los dos líderes
en la misma V. No se obtiene un límite uniforme para la duración con
los resultados anteriores.

