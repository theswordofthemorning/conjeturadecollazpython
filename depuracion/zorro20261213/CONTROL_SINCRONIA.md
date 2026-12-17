# Ratón, Leonas, Cigarras y Vicuñas · Cuándo cambia el lado que llega primero

16 de diciembre de 2026 · C120, B111 y A110 · [Teorema](DOS_REPRESENTANTES.md) · [Cifras](sincronia_20261216.txt) · [Cruces](cruce_sincronia_20261216.jsonl) · [Evidencia](evidencia_sincronia.txt)

## Todos los plazos posteriores al corte

En T positivo continuado después de 1 se toma h=13…21, L=2^(h+1), H=⌊6h/5⌋. Para k<L se usan 9k+2 con código 2k y 81k+20 con código 2k+1. Se excluye sólo la componente de 1, que no añade hojas. Se cuenta cada componente una vez por corte. La subpoblación es la de [mínimos elegidos](CONTROL_TRANSICION.md) con código w en [L,2L). Se conserva el mismo w al prolongar.

| Población | Total | Con varios lados | Basta un lado fijo | Hacen falta dos |
|---|---:|---:|---:|---:|
| Componentes fuera de 1 | 235 166 | 71 089 | 235 152 | 14 |
| Con mínimo en la franja | 138 194 | 30 713 | 138 191 | 3 |

Un solo lado fijo cubre una componente si el mismo código alcanza en cada plazo todas las hojas que estarían presentes prolongando todos sus lados. En **124 123 de 138 194** casos el propio mínimo lo consigue. Entre las 30 713 componentes de esta población con varios lados, lo consigue en **16 642**. La primera salida más temprana corresponde al propio mínimo en 124 124 casos y la primera visita al valor común en 124 127, admitiendo empates. El retraso máximo de la visita del mínimo respecto de la más temprana es de 76 pasos.

Los 419 655 lados se cotejaron con las [prolongaciones hasta H+5](CONTROL_PROLONGACIONES.md). Salen en ese plazo 167 964. El máximo de I−H fue 203. En 18 745 lados se aplica al menos una reducción recursiva y el máximo de d es 4. El máximo de K−I es 16. Estos máximos son observados.

## Los tres mínimos con relevo obligatorio

Cada celda de lado recoge el código seguido por (I,J,K) en fechas absolutas.

| h | Sumidero | Primer lado | Segundo lado |
|---:|---:|---|---|
| 19 | 7164199 | 1240981 (26,27,30) | 1861471 (26,29,29) |
| 20 | 57674731 | 2960119 (29,32,32) | 3946825 (28,34,34) |
| 20 | 90552283 | 3098359 (30,33,33) | 4131145 (29,35,35) |

En la primera fila hay empate en la salida. El primer código incorpora las hojas del valor común dos fechas antes. El segundo visita físicamente ese valor un paso antes y acaba ganando. En las otras dos filas el segundo código sale antes y pierde después.

## Dos vías de comprobación

[El cálculo de fechas](control_sincronia.py) comprueba cada pertenencia y tamaño contra los inventarios, busca la primera reducción al índice del sumidero y contrasta la fecha con la primera bajada a su marca desde después del corte. El programa verifica la visita física a Z y las cuentas de pares, y comprueba que en estos casos la órbita llega a 1, con tope de 1024 pasos que abortaría al agotarse.

Si un lado minimiza las tres fechas ya sirve para todo plazo. Quedan [45 conflictos](relevos_20261216.txt). Para decidir qué fechas cuentan, se parte de wₙ=18n+13. Sus hojas son exteriores porque la cuenta de pares hasta 1 es menor que la del sumidero. Lo mismo vale para sus sucesores hasta 1. Después sólo aparece la hoja 1. Todo terminal de la componente antigua tiene cuenta mayor o igual que la del sumidero por el [grafo orientado](SalidaExacta.lean). Así J sólo cuenta si Z aporta algo sobre wₙ, y K sólo si desde Z hay alguna adición posterior. La columna de tipos usa 0, 1 y 2 para esas tres etapas.

[El contraste](contraste_sincronia.py) rehace por separado todas las hojas de cada lado de los 45 conflictos hasta 1, reconstruye la unión inicial y compara las fechas de las hojas exteriores una a una. Calcula el mínimo número de lados por búsqueda directa entre subconjuntos. [El resultado](contraste_sincronia_20261216.txt) da altura, sumidero, lados, hojas iniciales, hojas exteriores, coste, pertenencia a la subpoblación y códigos suficientes. En los otros 31 conflictos basta un representante. Este control comparte los grupos iniciales con el primero. Ni la pertenencia a la red ni el censo completo se han formalizado en Lean.

## Reproducción

En esta carpeta, Q contiene los inventarios base de [las transiciones](CONTROL_TRANSICION.md) y P las tablas hojas de [las prolongaciones](CONTROL_PROLONGACIONES.md). Se parte del LEAN_PATH con los módulos anteriores y se añade un directorio temporal.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in ParesRelativos CaminoTerminal AlternativaTerminal RangoRelativo TramoComun TresFechas SincroniaHuellas DosRepresentantes CierreComponente
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_pares_relativos.py 65536
    sh medir_sincronia.sh "$R" 13 21
    python3 -B control_sincronia.py "$R" "$Q" "$P" "$R/relevos" "$R/cruce" 13 21 > "$R/cifras"
    python3 -B contraste_sincronia.py "$R/relevos" > "$R/contraste"
    cmp "$R/cifras" sincronia_20261216.txt
    cmp "$R/relevos" relevos_20261216.txt
    cmp "$R/cruce" cruce_sincronia_20261216.jsonl
    cmp "$R/contraste" contraste_sincronia_20261216.txt
