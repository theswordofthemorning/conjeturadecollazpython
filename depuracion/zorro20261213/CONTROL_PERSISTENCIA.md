# Ratón, Leonas, Cigarras y Vicuñas · Seguir el mismo mínimo

16 de diciembre de 2026 · C102, B93 y A92 · [Programa](control_persistencia.py) · [Cruces](cruce_persistencia_20261216.jsonl) · [Tablas](seguimiento_20261216.txt) · [Alturas y reproducción](CONTROL_ALTURAS.md) · [Evidencia](evidencia_persistencia.txt)

Se usa T en los positivos, mitad en pares y (3a+1)/2 en impares, prolongado tras 1. Para cada h=13…21 se fija L=2^(h+1), H=⌊6h/5⌋. Los dos lados de cada índice menor que L están presentes. Cada componente cuyo menor [elegido](INDUCCION_IMPARES.md) w está en [L,2L) aporta exactamente un voto. Las nueve franjas de w son disjuntas. La misma w se sigue aun cuando la franja ya sea antigua.

## Cinco fechas adicionales sin cambiar L

| h | Iniciales | Conservan w | Menor en la misma franja | Inferior positivo | Componente de 1 |
|---|---:|---:|---:|---:|---:|
| 13 | 528 | 345 | 3 | 0 | 180 |
| 14 | 959 | 617 | 8 | 7 | 327 |
| 15 | 1719 | 1153 | 8 | 8 | 550 |
| 16 | 3137 | 2130 | 11 | 25 | 971 |
| 17 | 5760 | 3938 | 23 | 30 | 1769 |
| 18 | 10573 | 7315 | 47 | 55 | 3156 |
| 19 | 19660 | 13676 | 59 | 88 | 5837 |
| 20 | 33336 | 23578 | 89 | 122 | 9547 |
| 21 | 62522 | 44013 | 170 | 231 | 18108 |
| Total | 138194 | 96765 | 418 | 566 | 40445 |

De los 41 429 descensos, 41 011 van por debajo de L, un **98,9910 %**. La componente de 1 explica 40 445 de ellos. El resto de los descensos lleva a un elegido positivo. En los datos antiguos la desaparición de todos los lados de una componente permitía inferir la bajada de franja por monotonía. Las nuevas tablas incluyen además todos los mínimos inferiores positivos y las componentes sin elegido. Sólo se omite la de código cero. Se compararon dos motores independientes, por flechas y por unión de intersecciones.

## Qué distingue a quienes continúan

Se calcula la cadena con selector P,D,R,V en ese orden. En todas estas entradas termina y se comprobó además la llegada por T. Se cuentan las [marcas inactivas](ENCUENTRO_MARCAS.md) en la red inicial y se vuelve a comprobar si queda alguna a H+5.

| Faltaban a H | Iniciales | Llegan a la componente de 1 a H+5 | Proporción |
|---|---:|---:|---:|
| Una | 55163 | 36601 | 66,35 % |
| Dos | 27379 | 3646 | 13,32 % |
| Tres o más | 55652 | 198 | 0,36 % |

Una sola marca pendiente explica 36 601 de los 40 445 enlaces con 1. En cambio, con una sola salida exterior de primer regreso hubo 33 788 enlaces en 116 341 casos, un 29,04 %. Con varias, 6657 en 21 853, un 30,46 %. La diferencia entre las dos clasificaciones importa. Una sola salida exterior puede dejar muchas flechas sin activar. La condición de activarlas todas es exacta, pero estas tasas son finitas y contar hasta 1 exige conocer la cadena completa.

## Al pasar de h a h+1

Para los 75 672 mínimos iniciales de h=13…20 se compara siempre con w. Escribir K=⌊6(h+1)/5⌋. Cada fila siguiente clasifica por las redes que alcanzan un elegido menor. La primera ampliación sólo admite lados nuevos, la segunda sólo aumenta el plazo.

| Ampliaciones suficientes | Casos |
|---|---:|
| Sólo (2L,H) de las dos parciales | 28866 |
| Sólo (L,K) de las dos parciales | 1930 |
| Cualquiera de las dos parciales | 4856 |
| Se requiere (2L,K) | 1977 |
| Ninguna, incluido el cambio conjunto | 38043 |

En total descienden 37 629. Entre los 25 545 que admiten alguna salida inicial al duplicar L descienden 15 734. Entre los otros 50 127 descienden 21 895. Admitir una salida concreta no es necesario ni suficiente. De los 30 183 con una sola marca pendiente descienden 22 950 frente a 14 679 de los 45 489 restantes. Hay diferencias de población entre este experimento y el de cinco pasos.

Los [datos de seguimiento](seguimiento_20261216.txt) indican por fila la altura inicial, la actual, la población fija, quienes conservan w, los absorbidos por otro mínimo positivo y los conectados con 1. Una fila de masa da altura, mínimo que maximiza la [cuenta de franja](MASA_PERSISTENTE.md), esa cuenta, tamaño de su componente, mayor tamaño con mínimo positivo y menor mínimo positivo. En h=21 alcanza 184 izquierdos entre 369 lados. Nueve alturas no determinan una tasa de crecimiento.
