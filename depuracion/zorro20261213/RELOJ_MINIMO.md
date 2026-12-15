# Ratón y Leonas · Dos relojes para un mismo origen

15 de diciembre de 2026 · [Población](FRACCION_EN_PIE.md) · [Visita de un paso](VEINTIOCHO_UN_PASO.md) · [El extremo superior](TRES_PASOS_MAS.md)

**En 14 185 de las 357 070 clases enlazadas se puede acortar el trayecto del menor esperando hasta el corte 25.** El mayor ahorro es de 17 pasos. El extremo contrario aparece en un solo padre y obliga a admitir hasta tres pasos más que el origen en la primera visita.

Usamos T en los positivos, x/2 en pares y (3x+1)/2 en impares. Se continúa después de llegar a 1. El reloj empieza en cero. El peso w de un tramo cuenta sus entradas impares. Se trabaja en las clases de paso 9·2²⁵ de los 6800 padres que permanecen con pendiente al menos uno en todos los prefijos y tienen [visita afín F](MESETA_UNIVERSAL.md#qué-visita-se-admite) hasta 25. La referencia para los dos relojes es siempre el mismo origen n.

* H es la primera fecha con F. J es el menor reloj de un visitante en H.
* K es el menor reloj en cualquier encuentro hasta 25. G es la primera fecha que lo consigue.

El visitante puede cambiar. Por ejemplo, para n=210575359 la primera reunión es en H=23. El menor 177672959 llega en 18 pasos al sitio 1080581996. Dos pasos del origen después, el menor 180096999 llega en un solo paso a 270145499. Hay 70 clases que ahorran 17 pasos.

| Tope del reloj del menor | J dentro del tope | K dentro del tope |
|---:|---:|---:|
| 1 | 215090 | 229195 |
| 21 | 357050 | 357050 |
| 23 | 357065 | 357065 |
| 25 | 357065 | 357065 |
| 26 | 357067 | 357067 |
| 27 | 357069 | 357069 |
| 28 | 357070 | 357070 |

Sólo tres primeras apariciones necesitan J>H. Son cinco clases al prolongarlas hasta 25. Las tres proceden del padre 578671. La tabla usa los primeros representantes de cada aparición.

| H | J | n | Menor | Sitio |
|---:|---:|---:|---:|---:|
| 23 | 26 | 9426031 | 8378695 | 16123448 |
| 24 | 27 | 141546607 | 125819207 | 363178100 |
| 25 | 28 | 28300399 | 25155911 | 108919100 |

La pauta 9m=8n+7 conduce a una [familia infinita de encuentros forzados](TRES_PASOS_MAS.md). El recuento por sí solo no prueba esa identidad para otros orígenes.

## Comprobación

[Por padre](reloj_minimo_20261215.jsonl) se conserva r y una lista de filas con palabra, H, J, G y K. La palabra usa nueve cifras desde el tiempo 16 con la primera en el bit alto. [Los 29 cruces](cruce_reloj_minimo_20261215.jsonl) comparan J y K bajo el mismo tope, de 0 a 28. Al trasladar una clase se consideran también las pendientes estrictamente menores que el paso. En este recuento se comprueba que el mínimo ya se consigue en el representante original. No se añade una población nueva a la cobertura por densidades.

    python3 -B control_reloj_minimo.py --ruta .
    python3 -B verificar_reloj_minimo.py --ruta . --pendientes "$directorio/pendientes.txt"

El [primer cálculo](control_reloj_minimo.py) retrocede hasta cada impar y reutiliza los prefijos del [corte 25](fraccion_en_pie_20261215.jsonl). El [segundo](verificar_reloj_minimo.py) recorre los índices físicos y deriva los dos mínimos paso a paso desde la primera F registrada. Los padres se exportan como lista con `#eval QuinceMenos.pendientes`. Véanse [ahorros](evidencia_reloj_minimo.txt) y [control](evidencia_verificar_reloj_minimo.txt). Las dos cuentas dependen de la tabla de primeras F, contrastada por separado en el estudio de población.
