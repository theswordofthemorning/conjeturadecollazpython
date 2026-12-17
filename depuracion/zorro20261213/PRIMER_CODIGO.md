# Ratón, Leonas, Cigarras y Vicuñas · Primera hoja con código menor

17 de diciembre de 2026 · C154, B145 y A144 · [Lista](LISTA_TERMINALES.md) · [Población](CONTROL_CAMBIO_ALTURA.md) · [Evidencia](evidencia_primer_codigo.txt)

## Qué se busca

Se itera T sobre positivos, a/2 para pares y (3a+1)/2 para impares, incluso tras 1. La fecha es el número de pasos de T. Las bajadas P, D, R y V no consumen fechas. A cada terminal s le corresponde un [índice distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal) l. Si s=3l se toma l=s/3. Si s=6l+1 se toma l=⌊s/6⌋, incluido l=0 para 1. Su [código](INDUCCION_IMPARES.md) es

    C(s)=2⌊l/9⌋+1 si l≡2 módulo 9, y 2l en cualquier otro caso.

Con la prioridad R, D, P, V, la hoja inicial del origen 9l+2 es precisamente s. Primero R da 6l+1. Si es terminal, el coste inicial A es cero. Si corresponde a 3l, la bajada V permite llegar a 3l con coste uno, pues l≡1 módulo 4 y F(6l+1)=3F(3l)≡1 módulo 4. No se admite otra regla antes de V allí. Cada elegido v empieza por su propio terminal.

Fijar v>0 elegido y x su origen. Definir D(v,H) como la existencia de un terminal s en S(H,x) con C(s)<v. Este criterio mira sólo las fechas del mismo x y el índice distinguido de la hoja. La [red completa](RED_HUELLAS.md) también permite otros testigos y cadenas.

**Collatz equivale a que para todo elegido positivo exista H con D(v,H).** Si x llega a 1 sirve la hoja de código cero. Si se cumple D, la hoja s también aparece a fecha cero en el origen del elegido C(s). Las dos órbitas se reúnen, así que se puede inducir en el código. [PrimerCodigo.criterio](PrimerCodigo.lean) verifica la equivalencia. El mismo archivo prueba que se obtiene Menor en cualquier red que admita v.

## La hora del primer código menor

Recorrer la lista desde el punto inicial de x, con todas las flechas habilitadas. Si se encuentra un primer terminal con código menor, llamar τ a su hora. El presupuesto final J(H) es el número de entradas pares en 0…H−1 más B(Tᴴx). Se cumple

    D(v,H)  ⇔  τ existe y τ≤J(H).

Es la aplicación de [ListaTerminales.hojas](ListaTerminales.lean) en [PrimerCodigo.tiempo](PrimerCodigo.lean). Las horas de flechas aumentan estrictamente. J(H) no decrece por [PesoPrefijo.una](PesoPrefijo.lean). Si no se alcanza un código menor no se define τ.

Una primera aparición en fecha positiva exige un paso impar. En un paso par todas las hojas de la nueva fecha ya estaban en la anterior por P. En particular, el primer descenso ordinario Tⁱx<x y la primera fecha que cumple D **nunca empatan**. [PrimerCodigo.sinEmpate](PrimerCodigo.lean) prueba que en la fecha de D, si la anterior aún era ≥x, se está estrictamente por encima de x.

## Pendientes de la ampliación conjunta

Partimos de los 22676 mínimos elegidos de la [medición anterior](CONTROL_CAMBIO_ALTURA.md), uno por componente con mínimo en [L,2L), L=2^(h+1), H=⌊6h/5⌋. Al duplicar el límite y dar el plazo de la altura siguiente quedaban 11507. Conservamos exactamente esos códigos. Para ellos se aumenta el plazo del origen, sin buscar nuevos intermediarios. Las columnas hasta 10H cuentan acumulados con D.

| h | H | Pendientes | 2H | 3H | 5H | 10H | Última primera fecha |
|---|---:|---:|---:|---:|---:|---:|---:|
| 13 | 15 | 262 | 96 | 182 | 240 | 262 | 143 |
| 14 | 16 | 429 | 136 | 288 | 397 | 428 | 179 |
| 15 | 18 | 884 | 376 | 656 | 840 | 884 | 170 |
| 16 | 19 | 1566 | 608 | 1154 | 1507 | 1566 | 164 |
| 17 | 20 | 2936 | 1270 | 2249 | 2830 | 2936 | 198 |
| 18 | 21 | 5430 | 2436 | 4270 | 5251 | 5427 | 292 |
| Total | | 11507 | 4922 | 8799 | 11065 | 11503 | 292 |

Entre esos 11507, el primer descenso de valor se adelanta en 9494 y el de código en 2013. Los cuatro que necesitan más de 10H tienen códigos 64215, 838855, 860919 y 1035031, con primeras fechas 179, 292, 229 y 224 respectivamente.

En la población inicial de 22676 hay 14077 descensos por D a plazo 2H. Comparten 9155 con los 11169 de la ampliación conjunta. Todos los 22676 cumplen D a más tardar en 292, con un máximo observado de 36 flechas y hora máxima 122. Son tres máximos separados. No se obtiene una cota uniforme para otras alturas ni una ampliación de la cobertura numérica conocida de Collatz.

## Por qué 292 es necesario para 838855

Para x=33973607 el valor ordinario ya baja en fecha 268. La primera hora de código menor es 122 tras 35 flechas. J(291)=109 y J(292)=125. En fecha 292 aparece 26344739. Desde allí, VDDPDVDVDVPVDV da el terminal 18315, cuyo índice 6105 tiene código 12210.

[BordePrimerCodigo.exacto](BordePrimerCodigo.lean) demuestra para todo H que D(838855,H) equivale a H≥292. Verifica directamente las 292 fechas anteriores, la pertenencia de la hoja y las catorce bajadas. Para la exclusión se comprueban todas las ramas con combustible 96. Agotar el combustible sin resolver una rama hace fallar el certificado. Si no se confirma la descomposición de a+1 dentro de 64 divisiones, la comprobación conserva ambos residuos posibles de F. La decisión finita se valida en el núcleo de Lean.

## Reproducción y alcance

El [programa](control_primer_codigo.py) calcula τ con la lista y enumera por separado las hojas de todas las fechas hasta la primera que sirve. Verifica la pertenencia del terminal al origen menor. Parte de las tablas auxiliares de [cambio de altura](CONTROL_CAMBIO_ALTURA.md#reproducción) con directorio temporal absoluto d. Desde esta carpeta ejecutar

    python3 -B control_primer_codigo.py "$d" "$d" --desde 13 --hasta 18 --plazo 320

Comparar [distribuciones y testigos](primer_codigo_20261217.jsonl), [cruces](cruce_primer_codigo_20261217.jsonl) y [evidencia](evidencia_primer_codigo.txt). El tope 320 hace fallar el control si falta un descenso. Para Lean se compilan los dos módulos indicados tras las dependencias de [periodo terminal](evidencia_periodo.txt). La selección de la población y sus conteos son externos a Lean. La necesidad de 292 se refiere sólo al criterio D del origen indicado.
