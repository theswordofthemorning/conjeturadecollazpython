# Patrones y mínimos en el árbol de los padres

**Nota de trabajo de fase 4 · 20 de diciembre de 2026 · Sin publicar.**
Propuesta de Omar para una etapa posterior. Las preguntas de esta
nota quedan en reserva bajo el nombre «Modo Omniciente».

## Qué conviene distinguir

En un padre \(P_r(t)=r+589824t\), con \(t\) natural, el atajo de Collatz
divide por dos en los pares y aplica \((3x+1)/2\) en los impares.
Después de los 16 bits iniciales, un bit del parámetro determina un
paso adicional del recorrido dentro de cada casilla.

[F4-215](../../depuracion/fase4_20261218/CONTINUACIONES.md#f4-215-tamaño-de-la-ambigüedad)
estudia las prolongaciones de las casillas que superan F4-214. La
dimensión de Hausdorff \(H_2(4961/7863)\) corresponde a las ramas
2-ádicas admitidas por ese filtro. Queda abierta la cuestión de si
la misma regla de ramificación se reproduce a distintas escalas.

Al pasar de \(K\) a \(K+1\) bits, los dos hijos de un resto
\(0\le a<2^K\) tienen representantes \(a\) y \(a+2^K\).
El primero conserva al entero \(a\). Para reconocerlo hay que mirar
el bit del **parámetro**. El orden de las dos paridades del recorrido
puede variar con la casilla.

Dos ejemplos ilustran el papel de esa etiqueta. Para \(K\ge1\),
conservar sólo \(t\equiv1\bmod 2^K\) o sólo \(t\equiv-1\bmod 2^K\)
deja en ambos casos una casilla por nivel. En el primer ejemplo
siempre queda \(t=1\). En el segundo, el menor representante
es \(2^K-1\) y termina superando cualquier cota finita.
Ambos ejemplos son filtros ilustrativos.

## Preguntas para cuando se active la vía

* **Autosimilitud.** ¿Qué subárboles vuelven a aparecer al profundizar?
  ¿Se conserva también la etiqueta del hijo que mantiene al entero?
* **Invariantes de escala.** ¿Qué propiedades persisten al cambiar
  de profundidad y de padre?
* **Renormalización.** ¿Se pueden agrupar varias generaciones y
  recuperar la misma regla de paso? Si aparece una espiral en una
  representación, ¿qué relación aritmética reproduce cada vuelta?
* **Desplazamiento del mínimo.** ¿Hay una regla que obligue al menor
  representante a abandonar su casilla y que vuelva a valer para su
  sucesor, aunque los tiempos de espera sean distintos?

La pregunta central es si el mínimo acaba superando toda cota en
cada padre. [F4-59](../../depuracion/fase4_20261218/CEROS.md#lo-que-falta-para-todos-los-parámetros)
formaliza el criterio para su criba con signo. La posible regla de
repetición y su efecto sobre ese mínimo siguen pendientes.

## Cuándo abrir esta vía

Hasta entonces se mantiene la estrategia de
[F4-218](../../depuracion/fase4_20261218/IGUALES.md). Omar propuso
como señal ganar otro nueve consecutivo en la cobertura garantizada
por padre. Su ejemplo, de \(99{,}9999952\,\%\) a \(99{,}9999992\,\%\),
ilustra el cambio de cifra. Las garantías medidas y los criterios
de comparación están en el [estado de fase 4](../../depuracion/fase4_20261218/ESTADO.md#pausa-tras-f4-365).
