# Ratón, Leonas, Cigarras y Vicuñas · Cinco pasos tras los regresos exteriores

16 de diciembre de 2026 · C81, B72 y A71 · [Orden](ORDEN_REGRESO.md) · [Cruce](cruce_regreso_total_20261216.jsonl) · [Ejemplos](ejemplos_regreso_total_20261216.txt) · [Evidencia](evidencia_regreso_total.txt)

## Un solo antecedente izquierdo posible

Se usa T en positivos con división por dos al par y (3a+1)/2 al impar, incluso tras 1. La red admite ambos lados xₗ=9l+2 e yₗ=81l+20 con 0≤l<L=2ʰ⁺¹. Un pendiente es el menor código elegido de su componente si está en [L,2L). Hay pérdida de apoyo cuando existe en ella algún índice menor que el del pendiente. El [apoyo perdido](APOYO_OMITIDO.md) es necesariamente un lado derecho omitido.

Para H≥[D(h)](PLAZO_FUENTE.md#el-máximo-propio), sea yₘ un apoyo de ese tipo, v el código pendiente y a el menor índice de los antecedentes de yₘ. Se cumple 2a≥V(a)≥v≥L. El segundo índice es al menos 2a y por tanto queda fuera del rango de x. **Sólo xₐ puede ser un antecedente izquierdo admitido.** [TiempoRegreso.exterior](TiempoRegreso.lean) lo formaliza. La [clasificación por la derecha](ANTECEDENTES_Y.md) da a lo sumo una entrada derecha y [dos filas posibles](INTERNOS_Y.md) para los de índice inferior al del pendiente.

## Cambios al ampliar el plazo

Usar H=h para las mediciones históricas en h=12 y 16, y H=⌊6h/5⌋ en h=20 y 21. Se comparan los mismos códigos al ampliar el plazo común a H+5. Cada componente anterior está incluida en una posterior. Por ello los mínimos elegidos del plazo ampliado forman un subconjunto de los iniciales. Si un lado deja de estar pendiente hay una conexión a un elegido menor en la nueva red.

La tabla toma un voto por cada pendiente de H de la forma yₖ con k≡3 módulo 8 cuyo [primer regreso](BIYECCION_RETORNO.md#la-clase-derecha-tres-módulo-ocho) va a yᵦ con b≥L. El tiempo de regreso es t≥5. La columna de cinco pasos cuenta t=5, no el suplemento del plazo. Cuando t=5, el plazo ampliado permite considerar las H fechas siguientes al regreso, como expresa la [identidad de etiquetas](ETIQUETAS_REGRESO.md). No se añade yᵦ a los vértices admitidos.

| h | H | Exteriores | Siguen pendientes | Dejan de estarlo | t=5 | De ellos siguen | t>5 | De ellos siguen |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 145 | 104 | 41 | 59 | 41 | 86 | 63 |
| 16 | 16 | 1827 | 1269 | 558 | 535 | 353 | 1292 | 916 |
| 20 | 24 | 16303 | 11729 | 4574 | 4479 | 3099 | 11824 | 8630 |
| 21 | 25 | 30935 | 22173 | 8762 | 8362 | 5852 | 22573 | 16321 |

En la misma población se siguen los regresos sucesivos hasta encontrar el primer índice l≡2 módulo 4 o rebasar H+5, midiendo el tiempo acumulado desde yₖ. Este residuo es donde deja de ser aplicable la biyección restringida. En h=20 llegan a esa clase a tiempo 10 015 y siguen pendientes 6827 de ellos. En h=21 son 19 628 y 13 338. El [mapa total](REGRESO_TOTAL.md) sí permite continuar. Los conteos describen los plazos y no establecen una causa para el descenso.

## Apoyos mínimos y etiquetas

En las filas con pérdida de apoyo en H se utiliza sólo el apoyo de menor índice m. El exponente es ν₃(4m+1). Los antecedentes a y b son los dos menores de yₘ en orden de índice izquierdo.

| h | H | Con pérdida | Siguen pendientes | Exponente 5 | De ellos siguen | a<L | b<L |
|---|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 28 | 14 | 0 | 0 | 1 | 0 |
| 16 | 16 | 299 | 186 | 1 | 0 | 18 | 0 |
| 20 | 24 | 2753 | 1859 | 1 | 0 | 184 | 0 |
| 21 | 25 | 5158 | 3577 | 3 | 0 | 343 | 0 |

En las alturas históricas 12 y 16 el H inicial queda por debajo del máximo propio. En los cuatro niveles se contrastó por enumeración de todas las bajadas la identidad de etiquetas para cada código de la población inicial en ambos plazos. Sólo difiere en un código de h=12,H=12. El contraejemplo formal de [h=12,H=14](ETIQUETAS_REGRESO.md#el-margen-y-su-límite) utiliza el plazo de seis quintos, en otra población.

## Reproducción

D contiene las ocho tablas p de [control de sumideros](CONTROL_SUMIDEROS.md#reproducción), comprobadas por SHA-256. Con los módulos anteriores en LEAN_PATH, desde esta carpeta ejecutar

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in EtiquetasRegreso RegresoQuinto RegresoTrece TramoGeneral RegresoTotal FibraRegreso CuentaRegreso ComunRegreso OrdenRegreso DosMenoresRegreso TiempoRegreso
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_regreso_total.py "$D" "$R/cruce" "$R/ejemplos" --destinos 32768 --origenes 65536
    cmp "$R/cruce" cruce_regreso_total_20261216.jsonl
    cmp "$R/ejemplos" ejemplos_regreso_total_20261216.txt

El [control](control_regreso_total.py) recorre cada lista para 0≤j<32768, verifica los tiempos iterando T, comprueba las hojas comunes y coteja en sentido directo 0≤l<65536. Para los pendientes, el número de hojas de un lado está acotado por el total de su componente e iguala ese total si está aislado. Se controlan los dos plazos sobre los mismos códigos sin repetir la construcción completa de la red. Las afirmaciones universales se justifican por las pruebas enlazadas.
