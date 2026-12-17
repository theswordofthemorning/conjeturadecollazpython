# Ratón, Leonas, Cigarras y Vicuñas · Una cadena por cada clase ajena al 1

17 de diciembre de 2026 · C202, B193 y A192 · [Emparejamiento](EMPAREJAR_FUENTE.md) · [Evidencia](evidencia_rayo_fuente.txt)

En los positivos, T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. Dos positivos son de la misma clase si sus órbitas de T se encuentran. Llamar rayo a una sucesión infinita de terminales distintos f(0), f(1), … con una flecha del emparejamiento desde f(i) hasta f(i+1) para cada i≥0.

## Tres posibilidades

Sea b el menor positivo de la clase de x. Los nodos son los terminales mayores que 1. Todos los nodos de la clase pertenecen a circuitos del emparejamiento salvo los de la cadena que se indica en la tabla.

| Órbita ordinaria de x | Parte fuera de los circuitos |
| --- | --- |
| Llega a 1 | Vacía |
| Entra a un ciclo ajeno al 1 | Camino finito desde b hasta la fuente del único cierre de la clase |
| Tiende a infinito | Rayo desde b |

El camino finito admite longitud cero. La tabla es una clasificación condicional. Las dos últimas posibilidades siguen sin ejemplo ni exclusión general.

## Por qué se distingue el extremo

Un nodo sin salida es la fuente sₙ de un cierre. Está unido a dₙ=18n+13 y por tanto su órbita se encuentra con la de zₙ=27n+20. El [teorema del máximo](MAXIMO_CICLO.md) prueba que zₙ está en un ciclo ajeno a 1 y que dos cierres de una misma clase coinciden. A la inversa, si la órbita ordinaria se repite y no llega a 1, el tramo periódico contiene una marca con cierre. [FinFuente.criterio](FinFuente.lean) verifica ambas direcciones.

Por la [estructura de las clases](EMPAREJAR_FUENTE.md), el extremo pertenece a la cadena que sale del mínimo b. Si desde b se llega al extremo en k flechas, se alcanza cualquier nodo de esa cadena en a lo sumo k flechas. En efecto, una cadena más larga exigiría una salida en el extremo. Sin extremo y con b>1 se pueden tomar caminos arbitrariamente largos desde b. La unicidad de la salida fija cada posición y la falta de entrada en b impide toda repetición. [RayoFuente.equivalencia](RayoFuente.lean) certifica la equivalencia entre rayo desde b y ausencia de repetición ordinaria.

Una sucesión de naturales distintos acaba por encima de cada límite fijo, porque cada valor prohibido se visita a lo sumo una vez. Si T repite un valor, vuelve a él en fechas arbitrariamente grandes. [EscapeFuente.equivalencia](EscapeFuente.lean) formaliza la conclusión

    Tʲ(x) → ∞  ↔  existe un rayo desde b cuyos valores tienden a ∞.

No se usa monotonicidad de las sucesiones.

## Qué sucede en cortes finitos

    python3 -B control_rayo_fuente.py --inicio 10000 --cortes 20000 50000 100000 200000 --pasos 512

El [control](control_rayo_fuente.py) sigue las 920 cadenas con aristas que estaban abiertas al terminar el índice 10000.

| Último índice | Incorporadas a circuitos | Circuitos distintos | Pendientes |
| ---: | ---: | ---: | ---: |
| 20000 | 507 | 504 | 413 |
| 50000 | 763 | 750 | 157 |
| 100000 | 844 | 831 | 76 |
| 200000 | 882 | 868 | 38 |

El primer nodo de cada una de las 38 pendientes llega a 1 en hasta 512 pasos de T. Por tanto todas terminan incorporadas a circuitos. La [continuación por techos](CADENA_TECHO.md) calcula los índices exactos.
