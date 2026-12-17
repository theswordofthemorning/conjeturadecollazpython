# Ratón, Leonas, Cigarras y Vicuñas · Un tercero sin elegido resulta imprescindible

16 de diciembre de 2026 · C114, B105 y A104 · [Lean](TerceroExterior.lean) · [Control](control_terceros.py) · [Caminos](testigos_prolongaciones_20261216.txt) · [Evidencia](evidencia_prolongaciones.txt)

## Una fecha frente a cuatro

En T positivo con paso par x/2 e impar (3x+1)/2 sin detenerse tras 1, fijar L=2²² y H=25. Los lados de índice k<L tienen códigos 2k y 2k+1 para 9k+2 y 81k+20 respectivamente. El código elegido w=7283691 es el único lado de su componente. El código p=3836677 es el único de otra componente y carece de elegido. El código b=5913121 pertenece a la componente de 1. Los dos últimos códigos son derechos con índice par.

**El contacto con 1 al añadir una fecha requiere prolongar p.** Incluso permitiendo tres fechas adicionales para todos los demás, sin prolongar p la componente de w queda aislada. Al añadir cuatro, el propio w alcanza la conexión.

| Código | Valor inicial | Fecha | Valor | Bajadas y terminal |
|---:|---:|---:|---:|---|
| 7283691 | 294989465 | 25 | 378439708 | PRD hasta 94609927 |
| 3836677 | 155385398 | 26 | 8073380483 | VDDVPDPRR hasta 94609927 |
| 3836677 | 155385398 | 26 | 8073380483 | VDDVPDPDDPD hasta 44902759 |
| 5913121 | 239481380 | 4 | 44902759 | Sin bajadas |

El tramo VDDVPDP llega a 212872337, la marca de 94609927. El propio w pasa por esa marca a fecha 29. [TerceroExterior](TerceroExterior.lean) certifica los códigos, las fechas y la conexión entre w y b a plazo 26. La pertenencia inicial de b a la base y la necesidad de p proceden del recuento independiente de incidencias. Sólo dos lados tocan el exterior de la componente de w desde dentro o entran en ella desde fuera a lo largo de las cinco fechas. El primero es p en la fecha adicional uno y el segundo w en la cuatro. Sin el primero, antes de la cuarta no hay siquiera un primer enlace de salida, por muchos otros lados que se prolonguen.

## Cuándo es la única alternativa de un lado

En los [mismos mínimos](CONTROL_PROLONGACIONES.md) y los cinco plazos intermedios, el barrido por incidencias busca si una tercera componente consigue por sí sola el descenso y si falla cada uno de los dos extremos por separado. Hay cinco pares de mínimo y plazo, correspondientes a tres mínimos.

| h | Mínimo w | Tercero p | Fechas adicionales en que es exclusivo | Primera fecha adicional propia |
|---:|---:|---:|---|---:|
| 18 | 718983 | 757447 | 2 | 3 |
| 20 | 2884295 | 3038599 | 3 | 4 |
| 21 | 7283691 | 3836677 | 1, 2 y 3 | 4 |

En los tres casos las únicas incidencias son las indicadas, de modo que la necesidad alcanza incluso a combinaciones que excluyan p. Los dos primeros terceros tienen un elegido mayor que w. En el tercero la componente carece de elegido. Al primer mínimo su fecha propia le da la marca por V, mientras que los otros dos la visitan directamente. La [igualdad sin límite de tiempo](PROLONGACION_TOTAL.md) entre lados de una misma componente es compatible con estos adelantos desde otra componente.
