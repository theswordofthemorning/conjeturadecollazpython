# Ratón, Leonas, Cigarras y Vicuñas · Dos extremos frente a todas las ramas

16 de diciembre de 2026 · C128, B119 y A118 · [Evidencia](evidencia_extremos.txt)

## Corte y población

T positivo continuado tras 1. Para h=13…21, L=2^(h+1) y H=⌊6h/5⌋ se sigue cada lado de código 2k para 9k+2 o 2k+1 para 81k+20, k<L, fuera de la componente de 1. Se conservan las repeticiones entre cortes. Ya se había comprobado [la llegada de estos lados](CONTROL_SINCRONIA.md). Este control vuelve a exigir la llegada en hasta 1024 pasos y recorre todas las fechas hasta ella.

| Etapa | Suma sobre 419 655 lados |
|---|---:|
| Hojas distintas en la fecha cero | 518 161 |
| Visitas ordinarias a 20 módulo 27 entre 2 y H+2 | 1 524 395 |
| Hojas de la huella propia hasta H | 2 059 242 |
| Visitas desde 2 hasta la del sumidero de la componente | 2 630 634 |

Se cuentan hojas distintas dentro de cada fila individual. La última cantidad se refiere a la lista del lado, no al tamaño total de su componente. En 161 324 lados la componente cubre más visitas de esa lista que la huella propia. El desfase entre la visita al último terminal propio y la visita al del sumidero llega a 201 pasos.

## Controles

[El programa en C++](extremos_visitas.cpp) reconstruye la red, expande todas las bajadas hasta H y consulta cada visita ordinaria por su etiqueta. Revisa que la huella propia sea un prefijo de la lista hasta el sumidero y que ninguna visita ajena a la componente se intercale. La última fecha con alguna hoja antigua se obtiene abriendo las ramas hasta nodos de la red o terminales. Coincidió siempre con [K−2](ULTIMA_HOJA.md).

[El contraste con enteros](control_extremos_visitas.py) obtiene los dos extremos mediante rutas separadas sobre x y Tᴴ(x) y contrasta sus fechas con las visitas directas. En los 419 655 lados coinciden ambos terminales, las posiciones y las fechas del primer y último elemento propio. La [lectura local](visitas_corte.py) emplea otro enumerador de hojas en Tᴴ(x) y recupera la cantidad anticipada A de [la fórmula](LECTURA_CORTE.md). La corrección por previa se aplicó 60 871 veces.

| A | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Lados | 313 160 | 98 103 | 8 094 | 291 | 7 |

En 45 335 casos el valor del último terminal propio se visita en H+4. El máximo es H+41. En [las cifras](extremos_20261216.txt), adelanto_max resta H+2 y extra_max es la diferencia entre las fechas de las dos últimas etiquetas, la colectiva y la propia. [El recuento local](lectura_corte_20261216.txt) y [el cruce](cruce_extremos_20261216.jsonl) conservan cada altura.

Por separado [control_regla.py](control_regla.py) abre todas las rutas para 1≤x≤65 536. En 1 663 931 caminos comprueba las fechas por peso de palabra para los terminales distintos de 1. Las 105 941 rutas que dan prioridad a R aciertan el primer terminal y la fecha o la ausencia de visita desde la segunda fecha. Son mediciones externas. La [prueba de la primera visita](PRIORIDAD_R.md) cubre toda entrada positiva.

## Reproducción

La [evidencia del 16](evidencia_extremos.txt) conserva los nombres y huellas del commit `874f373`. Sus módulos `PrioridadR` y `UltimaHoja` se llaman [PrioridadVisita](PrioridadVisita.lean) y [UltimaHojaAntigua](UltimaHojaAntigua.lean) desde la integración del 17. El segundo también cambia de espacio de nombres. Los módulos [PrioridadR](PrioridadR.lean) y [UltimaHoja](UltimaHoja.lean) actuales corresponden a la [lista de terminales](LISTA_TERMINALES.md). La [comprobación conjunta](evidencia_integracion_20261217.txt) recoge las huellas actualizadas y los axiomas de doce resultados al importar ambas líneas.

En esta carpeta, G contiene grupos de [sincronía](CONTROL_SINCRONIA.md) y B los inventarios y raíces de [transición](CONTROL_TRANSICION.md). Añadir un directorio temporal al LEAN_PATH con los módulos previos. El primer programa comparte con el censo anterior el cálculo de la red inicial.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in RetornoFuente VisitaFuente DiccionarioFuente PrimeraPrevia PrimeraVertical PrioridadVisita SelectorPrimera UltimaHojaAntigua IntervaloVisitas SelectorFinal ExtremoMonotono EntreExtremos AnticipoVisitas LecturaCorte
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_regla.py 65536
    sh medir_extremos.sh "$R" "$G" 13 21
    python3 -B control_extremos_visitas.py "$R" "$B" "$G" "$R/a" 13 21 > "$R/cifras"
    python3 -B visitas_corte.py "$R" "$G" 13 21 > "$R/corte"
    python3 -B estratos_visitas.py "$R" "$B" 13 21 "$R/b" > "$R/estratos"
    cat "$R/a" "$R/b" > "$R/cruce"
    cmp "$R/cifras" extremos_20261216.txt
    cmp "$R/corte" lectura_corte_20261216.txt
    cmp "$R/estratos" estratos_20261216.txt
    cmp "$R/cruce" cruce_extremos_20261216.jsonl

El nombre histórico [control_extremos.py](control_extremos.py) conserva la invocación de seis argumentos y las importaciones. [control_extremos_visitas.py](control_extremos_visitas.py) guarda el programa de esta medición con la misma huella SHA-256.
