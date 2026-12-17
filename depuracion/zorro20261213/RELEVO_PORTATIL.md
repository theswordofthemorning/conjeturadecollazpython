# Relevo del Zorro a la laptop

16 de diciembre de 2026 · [Estado breve](../../ESTADO_INVESTIGACION.md) · [Balance](RECORRIDO.md#balance-del-16-de-diciembre) · [Últimas tandas](TANDAS.md#c146-b137-y-a136--qué-cuenta-cada-resultado-de-la-literatura)

**Decisión de Omar.** Continuar la investigación de fase 3 en la laptop. Quedan pendientes la preparación y publicación de papers. Mantener la línea de los mismos mínimos hasta obtener un cierre o identificar qué obstáculo se repite. Entonces buscar una vía adyacente. No se presupone que las órbitas terminen. La división de la base también queda aplazada.

## Por dónde retomar

El corte del 16 terminó en C148, B139 y A138. La [integración del 17](TANDAS.md#correspondencia-de-las-tandas-del-17-de-diciembre) llega a C230, B221 y A220. Consultar primero el [contraste con la literatura](CONTRASTE_FASE_TRES.md), la [deducción sobre masa](MASA_LIMITE.md) y el [control por lado](CONTROL_LITERATURA.md).

En positivos se usa T, mitad en pares y (3x+1)/2 en impares, prolongado después de 1. En [Red(L,H)](RED_HUELLAS.md), L=2^(h+1), H=⌊6h/5⌋, los códigos 2k y 2k+1 representan 9k+2 y 81k+20 con k<L. V es el menor [código elegido](INDUCCION_IMPARES.md) en la componente. La base tiene V=0.

1. **C.** Fijar un elegido v>0 que sigue siendo mínimo. Preguntar qué impediría que su componente recibiera una fracción positiva de los izquierdos con L/2≤k<L a todas las alturas grandes. Separar [ciclos](RETORNO_FUENTE.md) y [fuga](RANGO_RELATIVO.md). Conservar la [vía de las tablas de exponente 0,91](MITAD_NUEVA.md) para trabajar sin los supuestos analíticos recientes.
2. **B.** Conservar v y seguir el sumidero al aumentar L y H. Si V baja, la obligación original se reduce al elegido menor sin presuponer que haya llegado a 1. No sustituir v por el nuevo mínimo en la cohorte. Distinguir una salida propia de la [entrada de un lado exterior](ENTRADA_FORZADA.md). La [ventana de visitas](PREFIJO_EXACTO.md) y la [demora 3B−5](DEMORA_VISITAS.md) permiten trabajar con prefijos finitos.
3. **A.** Empezar con h=13…21 ya disponibles. Por cada v fijo, comparar la masa izquierda de cada mitad nueva, la que permanece al corte siguiente y la que termina en la base. Separar el cambio de altura de sumar cinco fechas con L fijo. No confundir el máximo por altura con la trayectoria de quien logró el máximo. Conservar como controles el [seguimiento anterior](CONTROL_PERSISTENCIA.md) y los [casos de entrada](CONTROL_ENTRADA.md).

## Qué cambió con la literatura

* [Weaver 111](https://rstation.ai/r/collatz/posts/111) ya estudia la mayor componente fuera de 1 bajo un techo. Nuestra red permite un prefijo libre de altura. Bajo los resultados de [Leen](https://doi.org/10.5281/zenodo.23269488), si L y H crecen, la masa relativa se concentra en los mínimos permanentes con el peso de sus clases completas. Con la positividad de [Mazur](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), bastaría que la mayor masa fuera de la base fuese o(L) en una subsucesión. **Falta probar esa cota.**
* [Weaver y Wren 110](https://rstation.ai/problems/collatz/papers/110) permiten, bajo su estimación de concentración, usar el paso h+⌊5h/48⌋. El exponente H₂(log₃ 2)−1/240 ≈ 0,945789 acota la **cantidad de mínimos nuevos**. No controla la masa de v fijo. Lean comprueba las comparaciones aritméticas y la transferencia finita. Las hipótesis externas y los límites siguen sujetos a auditoría.
* La ley de pares de [Petojević y Tamura](https://arxiv.org/pdf/2611.39424#page=87) vale antes de seleccionar. El mínimo nuevo ya excluye la reunión con su desplazado en 648. El primer encuentro de [Weaver 178](https://rstation.ai/problems/collatz/papers/178/v1) vale cero en nuestros lados, porque (2x−1)/3 llega a x en un paso. El visitante puede no ser elegido.
* [41 011 de 41 429 descensos](CONTROL_TRANSICION.md) bajan de franja. Al separar las 40 445 entradas en la base quedan 566 de 984. Cambiando la unidad a lados izquierdos nuevos fuera de la base, **27 570 de 33 780** tienen un mínimo anterior. Los tres cocientes son finitos y sus denominadores difieren.

## Arranque desde un clon actualizado de main

Desde la raíz, con Git LFS disponible, comprobar que se descargó la base del corte. El corte integrado del 17 reúne 2 625 afirmaciones. Comparar la huella del archivo con la indicada por `git show HEAD:afirmaciones.db`. Se conservan el registro, el generador y las tablas de fase 3. No hace falta regenerar SQLite para comenzar.

    git lfs pull --include="afirmaciones.db"
    git lfs fsck --objects HEAD
    sha256sum afirmaciones.db
    sqlite3 -readonly afirmaciones.db 'SELECT count(*) FROM afirmaciones;'
    sqlite3 -readonly afirmaciones.db "SELECT serie,sum(total),sum(copa) FROM fase3conteos WHERE serie LIKE 'literatura_%' GROUP BY serie;"

En el corte del 16 (commit `874f373`) había 2 218 afirmaciones y la huella SHA-256 era `465a4bd4fc8e6e658a5db33159090a69bff3bf4c7d1c499aac4d56abc3e5bc90`. El [mapa](../mapa20261011/MapaDependenciasComplex.html#base) funciona sin conexión.

### Datos individuales sin repetir los censos

El [paquete de mínimos](minimos_20261216.tar.xz) contiene 88 tablas de enteros de [transición](CONTROL_TRANSICION.md#reproducción) y [sincronía](CONTROL_SINCRONIA.md), unos 138 MiB descomprimidos. SHA-256 `0c06eb351bb5132548166896bbcaa43ba8bb1eda442177d2b13cfcf29f62e516`. Se pueden usar directamente desde una carpeta temporal nueva.

    cd depuracion/zorro20261213
    trabajo=$(mktemp -d)
    mkdir "$trabajo/datos"
    tar -xJf minimos_20261216.tar.xz -C "$trabajo/datos"
    python3 -B control_transicion.py "$trabajo/datos" "$trabajo/salida"
    cmp "$trabajo/salida/cruce_transicion_20261216.jsonl" cruce_transicion_20261216.jsonl
    python3 -B control_literatura.py --base "$trabajo/datos" --grupos "$trabajo/datos" --cruce "$trabajo/cruces" --alturas 13 14 15 16 17 18 19 20 21
    cmp "$trabajo/cruces" cruce_literatura_20261216.jsonl

Para cada h, sustituir h por sus cifras en los nombres. Los archivos no tienen cabecera.

| Archivo | Clave y contenido |
|---|---|
| `baseh`, `plazoh` | Sumidero s, V (−1 sin elegido), mínimo bruto m, lados, hojas, izquierdos, izquierdos en la franja ancha, dos destinos auxiliares. Plazos H y H+5. |
| `crucebaseh`, `cruceplazoh` | m, V, lados, izquierdos, **izquierdos de la mitad nueva**, elegidos izquierdos y derechos de esa mitad. Unir por m dentro del mismo corte. |
| `ah.raices`, `ph.raices` | s inicial y s final al pasar a h+1 o a H+5, respectivamente. El primero termina en h=20. |
| `ah`, `ph`, `respuestash` | Flechas activadas en cada ampliación y consultas de terminales usadas por [control_transicion.py](control_transicion.py). |
| `gruposh` | Código de cada lado fuera de la base, s y valor de T en H+1. |

### Lean sin las cachés del equipo anterior

Con Lean 4.32.2 y Python 3, desde la raíz en una terminal nueva, el [preparador](preparar_relevo.py) genera las cuatro tablas auxiliares y copia las fuentes en orden de dependencias. Da prioridad a los módulos del Zorro cuando hay homónimos en Ratón. Las copias son de trabajo. Editar siempre los originales del repositorio.

    lean --version
    trabajo=$(mktemp -d)
    python3 -B depuracion/zorro20261213/preparar_relevo.py --salida "$trabajo/lean" TransferenciaMasa DemoraVisitas BarreraVisitas EntradaForzada HojasMinimo MasaMitad PrefijoExacto CotasAlcanzadas
    (
        set -eu
        cd "$trabajo/lean"
        export LEAN_PATH="$PWD"
        while read -r modulo; do
            lean -j1 -o "$modulo.olean" "$modulo.lean" > "$modulo.log"
        done < orden.txt
        cat TransferenciaMasa.log
    )

La [evidencia](evidencia_literatura.txt) incluye los axiomas comprobados y la huella del PDF local de Leen. Los textos externos se citan por enlace. Los ejecutables, cachés, otros temporales y copias de seguridad del equipo anterior no son necesarios para este arranque.
