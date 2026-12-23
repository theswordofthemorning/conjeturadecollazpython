# ¿Cuántas ramas entran de verdad? · R131–132

Codex B · 22 de diciembre de 2026 · [Red de una salida](CodexBRedFuncional.md)

En la red \(F\), el grado de entrada es el número de viajeros distintos
\(v\) tales que \(F(v)=w\). Se incluye la propia entrada si hay un lazo.
La cuenta incluye a todos los índices de los 6800 padres.

## R131 · Una entrada por capa

Sea \(z_i=T^i w\), con \(0\le i<k(w)\). Las entradas se corresponden
exactamente con las preimágenes de \(z_i\) que pertenecen al conjunto
cubierto \(C\), excluido \(z_{i-1}\) cuando \(i>0\). Si una existe,
proyectarla da el viajero entrante y la fecha \(i\) da su cita.
No pueden llegar dos viajeros distintos a la misma capa por esta vía.
Véanse [la biyección](cruces/CodexBEntradaPorCapa.lean#L28) y
[la unicidad](cruces/CodexBEntradaPorCapa.lean#L75).

La fecha 0 aporta una entrada si \(3\nmid w\). La fecha 1 siempre
aporta una. A partir de la segunda, una preimagen adicional es posible
exactamente para los restos 2 y 8 módulo 9. Se obtiene

\[
 \deg(w)=[3\nmid w]+1+
 \sum_{i=2}^{k(w)-1}[T^i w\bmod 9\in\{2,8\}].
\]

**Demostrado en Lean** en [criterio por restos](cruces/CodexBGradoEnNueve.lean#L86),
con [cotas](cruces/CodexBGradoDeLaSalida.lean#L82)
\(4\le\deg(w)\le k(w)\le45\). El mínimo se alcanza en toda la
subfamilia raíz → \(P_{6471}\) → \(t=64n\), a 6 bits y 0 tritos.
Su corte es 6 y su salida es \(P_{8191}(81n)\), a 0 bits y 4 tritos.
Véase [el mínimo](cruces/CodexBCuatroEntradas.lean#L44).

## R132 · Máximo exacto y todos los casos de igualdad

**Recuento exacto**, con la fórmula anterior. El máximo es 35.
Sólo lo alcanzan dos padres. Para cada fila de la tabla \(n\ge0\).

| Padre | Índice \(t\) | Condición | Profundidad final |
|---:|---|---|---|
| 327679 | \(406667+2^{21}n\) | cualquiera | 21 bits, 0 tritos |
| 327679 | \(5571027+2^{23}n\) | \(n\bmod32\in B\) | 28 bits, 0 tritos |
| 524287 | \(1804768+2^{21}n\) | cualquiera | 21 bits, 0 tritos |
| 524287 | \(2774824+2^{23}n\) | \((n+21)\bmod32\in B\) | 28 bits, 0 tritos |

Aquí \(B=\{0,1,2,4,6,8,9,12,16,17,20,21,22,23,24,25,28,30\}\).
En cada padre hay \(128+18=146\) clases de índices módulo \(2^{28}\).
La fracción en ese padre es \(73/134217728\).

Ambas listas se leen con un solo patrón. A un índice \(t\) de 524287
se le suma 178956971 módulo \(2^{28}\) para consultar la primera
lista. Es el inverso de 3 en ese módulo. Los orígenes tienen forma
\(2^{16}(5+9t)-1\) y \(2^{16}(8+9t)-1\). De ahí la traslación.
La coincidencia de los criterios completos de grado se comprueba
en el recuento.

## Cómo se cubrieron los índices infinitos

1. El [primer motor](control/CodexBGradosExtremos.cpp) parte de las
   salidas de fecha 16. A 16 tritos calcula llegadas garantizadas y una
   cota superior del grado que todavía puede acumularse. Una llegada
   más temprana impide que el viajero siga siendo dueño de esa capa.
   Para usar una llegada impar a partir de una proyección hacen falta
   todos los levantamientos pertinentes. Las cotas sólo descartan.
2. El [segundo motor](control/CodexBContrasteExtremos.cpp) usa 15
   tritos, recorre en sentido inverso las palabras candidatas y calcula
   las preimágenes laterales. Ambos dan las mismas 20 filas de fechas y
   prefijos que aún pueden alcanzar 35. Ninguna puede excederlo.
3. El [filtro entero](control/CodexBGradosExtremos.py) retiene la
   primera fecha \(d\) con 35 entradas. Al fijar los \(d-16\) bits
   correspondientes queda \(z+3^{p+2}n\) en esa fecha. Una visita
   competidora a fecha \(i<16\) tiene paso \(2^{16-i}3^{q+2}\).
   La divisibilidad ternaria se prueba primero y queda una condición
   binaria. Las visitas de fechas 16 a \(d\) se deciden con a lo sumo
   \(d-p\) tritos adicionales. En empate de fecha y peso, ambas
   progresiones de orígenes tienen el mismo incremento. El orden se
   conserva. Se comprueban todos los casos restantes.

[Recibo con candidatos, restos y huellas](evidencia/CodexBGradosExtremos.txt).
Para consultar un viajero se puede usar el modo corto.

```sh
python3 -IB control/CodexBGradosExtremos.py --consultar 239862284287
python3 -IB control/CodexBRedFuncional.py 239862284287 --pasos 1 --entradas
python3 -IB control/CodexBGradosExtremos.py
```

La cantidad de entradas por sí sola no identifica un destino.
Tanto una subfamilia del mínimo como una del máximo contienen
[copias de todos los viajeros](CodexBCuartoPiso.md).

