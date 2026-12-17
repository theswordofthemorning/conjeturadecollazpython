# Ratón, Leonas, Cigarras y Vicuñas · Qué conserva una cadena de terminales

16 de diciembre de 2026 · C116, B107 y A106 · [Ventaja](PARES_RELATIVOS.md) · [Trazas](CaminoTerminal.lean) · [Equivalencias](AlternativaTerminal.lean) · [Evidencia](evidencia_sincronia.txt)

## Tres comportamientos

Para T positivo, continuado después de 1, tomar cualquier x y cualquier sucesión f con f(0)∈S(x). De sₙ se pasa a cualquier hoja de wₙ=18n+13. Al llegar a 1 se permanece en 1. Hay al menos una traza por origen. Por ejemplo, se puede elegir siempre con el mismo selector de hojas. Las conclusiones siguientes admiten cambios de criterio en cada salto.

| Órbita ordinaria de x | Cualquier traza f |
|---|---|
| Visita 1 | Visita 1 |
| Es eventualmente periódica y evita 1 | Repite un valor y evita 1 |
| No repite ningún valor | Acaba por superar para siempre cualquier cota fija |

Las tres correspondencias son equivalencias. En una traza con elecciones libres, repetir un valor no obliga a repetir las elecciones posteriores. En la órbita ordinaria la regla sí es determinista. En positivos, no repetir equivale a tender a infinito.

## Demostración

Cada término es terminal y se alcanza mediante un prefijo de T desde x seguido de bajadas. Se aplica el [traslado](TRASLADO_BAJADAS.md) tantas veces como saltos. La [ventaja](PARES_RELATIVOS.md) entre f(i) y f(i+d) es al menos d. En el lazo artificial de 1 sirve el encuentro de tiempos 2 y 0. De x a f(i) la ventaja es al menos i.

Si f repite un valor, ese terminal lleva ventaja estricta sobre sí mismo y su órbita repite. Como tiene un encuentro con x, la órbita de x también acaba repitiendo. En la otra dirección, si x repite, sus valores están acotados y las bajadas decrecen. Por tanto están acotados todos los terminales accesibles y cualquier traza repite por finitud. A la inversa, acotar todos los terminales accesibles basta para forzar repetición usando una sola traza. Si no hay repetición, toda traza acaba dejando atrás cada intervalo finito.

Para distinguir la llegada se usa la cuenta E de entradas pares hasta el primer 1, sólo bajo la hipótesis de llegada. Se tiene i+E(f(i))≤E(x) mientras f no haya visitado 1, por [descenso estricto en las flechas](ParesTerminales.lean). Es imposible prolongar indefinidamente esa desigualdad. En sentido inverso, un encuentro con 1 implica llegada.

## Alcance

Este criterio permite ensayar la repetición sobre cualquier selector. Probar que toda traza elegida repite aún dejaría por excluir los ciclos ajenos a 1. La [cota uniforme](RANGO_RELATIVO.md) precisa qué tendría que hacer una órbita divergente, incluso si el selector se adapta al historial.
