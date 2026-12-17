# Ratón, Leonas, Cigarras y Vicuñas · La barrera en todos los lados de la componente

16 de diciembre de 2026 · C144, B135 y A134 · [Evidencia](evidencia_barrera.txt)

En las [redes de la ventana](ENTRADAS_BASE.md), T positivo, h=13…21, L=2^(h+1), H=⌊6h/5⌋, se estudian los 419 655 lados fuera de la base. Se continúa T incluso después de 1. B cuenta visitas a 20 módulo 27 en [H+3,K] hasta el primer encuentro con el valor de la fuente del sumidero. I es la primera fecha en que el lado sale de su componente antigua.

## Demora por lado

El [control por reducción](control_barrera.py) reconstruye I, verifica K, la separación de visitas, las [excepciones interiores](VISITAS_SALIDA.md) y el [límite inferior](DEMORA_VISITAS.md). Se cotejan las fechas hasta H+5 con las prolongaciones antiguas. Para 94 623 lados con B≥4 un [segundo control](control_entrada_forzada.py) reconstruye las hojas antiguas por visitas y todas las ramas nuevas hasta H+7. Ninguno sale en seis fechas. Cinco salen en la séptima.

| B | Lados | Mínimo I−H | Con igualdad en 3B−5 | Salen en cinco |
|---:|---:|---:|---:|---:|
| 3 | 44 834 | 4 | 152 | 202 |
| 4 | 29 538 | 7 | 5 | 0 |
| 5 | 19 789 | 11 | 0 | 0 |
| 6 | 13 151 | 15 | 0 | 0 |
| 7 | 9 359 | 19 | 0 | 0 |
| 8 | 6 406 | 22 | 0 | 0 |
| 9 | 4 688 | 27 | 0 | 0 |
| ≥10 | 11 692 | 34 | 0 | 0 |

En [el primer testigo de cuatro](barrera_20261216.txt), h=19, H=22, v=1 010 869, las fechas son 25, 28, 32, 36 e I=29. En B=3 las 202 salidas en cinco se descomponen en 152 de demora cuatro y 50 de demora cinco. La columna seis en el primer bloque del fichero cuenta sólo violaciones con B≥4.

## Por mínimo elegido de la franja

En [las ramas iniciales](HOJAS_MINIMO.md), de 3 083 mínimos izquierdos hay 2 516 con una hoja y 567 con dos. Entre los 135 111 derechos hay 95 481 con una, 39 308 con dos y 322 con tres.

De 138 194 mínimos w en [L,2L), en 4 223 se tiene B(w)≥4. En 4 136 de ellos algún compañero tiene B≤3. En 2 637 sale efectivamente algún compañero antes o en H+5. En el grupo de 4 136 se registran 1 109 descensos de w en cinco fechas. Entre los 87 con B≥4 en **todos** sus lados, 81 están solos, uno desciende y ninguno entra en la base. La [entrada forzada](ENTRADA_FORZADA.md) explica por qué ese único descenso necesita un contacto externo. Los [seis cruces](cruce_barrera_20261216.jsonl) tienen denominadores por altura y población. El filtro de los compañeros no presupone que causen todo descenso observado.

## Reproducción

Desde esta carpeta, usar B, E y P como rutas absolutas a los inventarios de [transición](CONTROL_TRANSICION.md), [extremos](CONTROL_EXTREMOS.md) y [prolongaciones](CONTROL_PROLONGACIONES.md). Incluir en LEAN_PATH los módulos anteriores.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in VisitasSalida DemoraVisitas BarreraVisitas EntradaForzada PisoMinimo RamasMinimo PrimeraRama HojasMinimo AislarMinimo CotasAlcanzadas
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_barrera.py "$B" "$E" "$P" "$R/cruce" 13 21 > "$R/barrera"
    python3 -B control_entrada_forzada.py "$B" "$E" "$P" 13 21 > "$R/entradas"
    cmp "$R/barrera" barrera_20261216.txt
    cmp "$R/entradas" entradas_forzadas_20261216.txt
    cmp "$R/cruce" cruce_barrera_20261216.jsonl
