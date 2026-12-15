# Ratón y Leonas · Los dos lados de la salida PI

15 de diciembre de 2026 · [Los 1544 prefijos](PREFIJOS_PIP.md) · [Criterio general](SALIDA_UNIVERSAL.md) · [Cuánto añaden](CRUCE_NIVELES_PIP.md) · [Tabla](TablaNivelesPIP.lean)

**En 1536 prefijos basta mirar a la izquierda para decidir F en una salida suficientemente larga.** En los otros ocho hay un único nivel disponible a la derecha. Su distancia puede ser dos o cuatro, aunque siempre falta el de distancia uno.

En positivos usar T, con división por dos en pares y (3n+1)/2 en impares. Se continúa después del 1. En la [tabla de prefijos](prefijos_pip_20261215.jsonl) tomar una fila I de padre r. Fijar el primer PIPI de esa clase, b, y tomar n=b+9·2²⁰t con t natural. El peso en 20 es 13. Escribir

    T²⁰(n)+1=2ᵃq,   q=3z,   x=T^(20+a)(n)=3ᵃq−1,   W=x+1.

En la salida PI se pide a≥1 y W≡3 módulo 4. Los h pasos de observación incluyen P e I. Para cada nivel L≥0 se compara x con y=3ᴸq−1 en esos h pasos. Se exige reunión en el mismo sitio y L+wₕ(y)=a+wₕ(x). La [cota general](SALIDA_UNIVERSAL.md) con B=7 asegura que, bajo su hipótesis, basta decidir qué niveles admiten visitante en 20+a entre max(0,a−E) y a+8, donde E=h−wₕ(x). Para h=21, E≤20 y a≥93 es suficiente.

## Niveles disponibles en el mismo origen

* **Izquierda, L<a.** Sirve m=2^(L+1)z−1 en j=L+1 pasos impares. Es positivo y menor que n por 9(T²⁰(n)+1)≤16n. Su coste 2^(L+1)·3¹⁴ cabe en el presupuesto. También se usa el [borde](BordeNivelesPIP.lean) k=a+1, con k=a−L cuando L≥0. En ese borde se toma y=m=z−1 y j=0, con exponente 14 y diferencia de peso k. Si z=1 el sitio cero nunca encuentra una órbita positiva. El borde amplía la condición suficiente para rachas cortas.
* **Centro y distancia uno.** Faltan ambos por la [exclusión anterior](SalidaSinDerecha.lean).
* **Derecha, L=a+d.** Para 2≤d≤8 se comprueba en b si algún menor llega a 3ᵈ(T²⁰(b)+1)−1 con exponente 15+d. Si lo hace se traslada al origen elegido y se prolonga por a impares. Para excluir un nivel se impone en cambio una racha de 18 impares y se invierte en el corte 38 con exponente 33+d. Se comprueba que no hay siquiera una inversa admisible sin exigir el orden. Basta ese corte porque (3/2)¹⁹>3⁷. La [meseta](NivelDerecho.lean) recorta cualquier visita a min(a,18), permite levantar su índice y prolongarla hasta 18. La recuperación del visitante daría una inversa en la fila comprobada.

| d disponible | Padres r módulo 589824 |
|---|---|
| 2 | 62575 |
| 4 | 56431, 187503, 274075, 334447, 384111, 449647, 580719 |
| Ninguno | Los otros 1536 de tipo I |

La disponibilidad vale para cualquier a con la divisibilidad indicada. Para la equivalencia con F sigue siendo necesaria una justificación de la longitud. El [conteo](CRUCE_NIVELES_PIP.md) separa ambos usos.

## Prueba comprobable

Después de [las filas FilasPIP](TERCERA_ENTRADA_PIP.md#alcance-formal), [el criterio general](SalidaUniversal.lean) y [SalidaSinDerecha](SalidaSinDerecha.lean), compilar [la tabla](TablaNivelesPIP.lean), [el traslado](NivelDerecho.lean), [la clasificación](DosLadosPIP.lean), [el borde](BordeNivelesPIP.lean) y [el criterio](CriterioNivelesPIP.lean). Con sus módulos y el directorio temporal en LEAN_PATH, ejecutar

    python3 -B certificar_niveles_pip.py --destino "$directorio/LadosPIP.lean"
    (cd "$directorio" && lean -s 65536 -j 1 -o LadosPIP.olean LadosPIP.lean)
    lean ConclusionNivelesPIP.lean

El [generador](certificar_niveles_pip.py) divide la misma lista de 1544 filas en bloques de 16. [La conclusión](ConclusionNivelesPIP.lean) aplica el criterio a cualquier fila de esa lista. La identificación de las filas entre los 6800 padres, las cuentas de reuniones y el descuento de coberturas anteriores se contrastan por separado.

Lean 4.32.2 comprobó los 1544 casos con `#print axioms todosLados` limitado a propext. La conclusión `todasLasFilas` usa propext, Classical.choice y Quot.sound.
