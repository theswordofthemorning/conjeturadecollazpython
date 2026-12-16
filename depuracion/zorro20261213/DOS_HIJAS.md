# Ratón y Leonas · Los dos índices que aparecen al duplicar una escala

15 de diciembre de 2026 · [Banda inicial](BANDA_ONCE.md) · [Consecuencias para la copa](ESCALAS.md)

Para T en los positivos, g(a) es la clase de reunión de 2a−1, con dos relojes independientes. H(a) significa g(a)=g(2a). Sea A(N) el número de fallos de H(q) en q≡11 módulo 12, 1≤q≤N. La ausencia de reunión se refiere a todos los tiempos. Para un índice b llamar cambio a g(b)≠g(⌈b/2⌉). Sea G(N) el número de cambios hasta N.

**Cada cambio señala una consulta fallida q con b/16≤q≤6144b. Una misma q puede explicar a lo sumo 27 cambios.** En particular

    G(N) ≤ 27 A(6144N).

La dirección inversa A(N)≤G(2N) es inmediata tomando b=2q.

## Los caminos

En el intervalo real (a−1,a] se usa el índice a. Al duplicar el argumento los índices serán 2a−1 y 2a. Para unir ambos al anterior se usan dos tablas.

| Destino b | Caminos | Aristas | Consultas | Banda de q |
|---|---:|---:|---:|---|
| [2a](banda_once_20261215.txt) | 35 | 757 | 120 | a/4 a 12288a |
| [2a−1](dos_hijas_20261215.txt) | 88 | 1451 | 208 | a/8 a 4096a |

Cada hoja a=mv+r, v≥0, da una cadena de identidades de [Ratón](../raton20261212/Banda.lean) con consultas condicionales H(q). La [segunda tabla](DosHijas.lean) cubre las 36 clases iniciales con particiones binarias hasta módulo 1152. Si el extremo b queda separado, al menos una de las consultas de su hoja falla. Para b par se tiene q≤6144b y para b impar q≤4096a≤4096b. La cota inferior común se sigue de b≤2a.

## La restricción simultánea

Una posición de consulta tiene q=uv+w, u>0, 12∣u y w≡11 módulo 12. Dados q y la posición, v es único y determina a y b. Para un mismo q=12k+11 sólo son admisibles las posiciones que satisfacen simultáneamente

    k ≡ (w−11)/12   módulo u/12.

El máximo de posiciones compatibles es 27. Para acotar se admite incluso v negativo. Primer cálculo, sumar las 328 indicadoras de congruencia sobre su período común de 17 915 904 valores de k. El primer q con carga modular máxima es 212123. Segundo cálculo, escribir cada módulo u como una potencia de 2 por una de 3. De entre las restricciones satisfechas por un q fijo elegir la de mayor potencia de 2 y la de mayor potencia de 3. Basta probar parejas de esos restos y contar las restricciones de potencias menores o iguales compatibles con ambas. Toda pareja admite un q por el teorema chino del resto. Los dos cálculos dan el mismo máximo.

Se acota el número de posiciones, sin presuponer que haya 27 cambios efectivos ni que q=212123 sea un fallo. Al elegir una posición fallida por cambio, dos cambios diferentes no pueden usar la misma posición con el mismo q. Esto prueba la cota.

## Control

[Generador y doble conteo](dos_hijas.py) · [Evidencia](evidencia_hijas.txt). Desde esta carpeta, con las dependencias de [BandaOnce](BandaOnce.lean) compiladas y el directorio temporal en LEAN_PATH, ejecutar

    lean -o "$directorio/DosHijas.olean" DosHijas.lean
    python3 -B dos_hijas.py --ruta . --destino "$directorio/TablaHijas.lean" --buscar
    (cd "$directorio" && lean -o TablaHijas.olean TablaHijas.lean)

Lean 4.32.2 comprueba los recorridos, las cotas por ambos extremos, la partición y la unicidad por posición. El máximo modular es un conteo exacto externo a Lean. El parámetro de búsqueda de [banda_once.py](banda_once.py) permite ahora elegir el segundo extremo. Con los valores originales se regenera el mismo certificado de 35 hojas byte a byte.
