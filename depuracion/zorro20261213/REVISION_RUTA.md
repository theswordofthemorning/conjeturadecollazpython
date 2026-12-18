# Cómo elegir la próxima ruta del Zorro

17 de diciembre de 2026 · [Objetivo](../../PREMISA_DE_INVESTIGACION.md) · [Tres preguntas](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) · [Balance](RECORRIDO.md#balance-del-17-de-diciembre)

**Propuesta para la siguiente tanda.** Fijar el mínimo elegido w y buscar una hoja de código menor desde cualquier lado de su componente. Empezar por los casos donde el propio w no aporta esa hoja a tiempo y otro lado sí. El objetivo es demostrar con un mismo parámetro la pertenencia de ese lado a la componente y el descenso a un elegido inferior en toda una progresión.

## Qué decide la elección

La [igualdad identitaria](../../FASE_2_RATON_CON_COLLATZ.md#cuándo-la-igualdad-identitaria-equivale-a-collatz) permite dos relojes. La [inducción por códigos](INDUCCION_IMPARES.md) permite reemplazar cada elegido positivo por otro estrictamente menor que comparte futuro. Habría que garantizar ese paso para **cada** elegido o justificar su llegada a la base por otra vía.

| Ruta revisada | Qué aporta | Qué falta para decidir un caso pendiente |
|---|---|---|
| [Casa y Perdices](../balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda) | Distingue fuga y ciclos. | Un control aritmético de una misma semilla al cambiar los bloques. |
| [Frontera de vecinos](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) | La recurrencia de 23 por bloques de 32 sería suficiente. | Una asignación entre bloques o una cota equivalente. Retomar la reutilización de [intermediarios](PESO_PUENTE.md) si permite controlar cuántos pendientes se asignan al mismo receptor. |
| [Masa por mínimo fijo](MITAD_NUEVA.md#criterio-y-límite) | Una cota superior suficientemente pequeña por mínimo persistente cerraría la inducción. | Controlar la misma componente a alturas crecientes. El [98,99 %](CONTROL_TRANSICION.md) se calcula entre quienes descendieron. |
| [Fuentes entrantes](FUENTE_ENTRANTE.md) | El origen distinguido de la fuente 3p da un código menor en 502 clases de 6561. | Encontrar otros visitantes y medir el solapamiento. La [existencia de una entrada de coste ≤6](UMBRAL_ENTRANTE.md) deja sin resolver el tamaño de su origen. |

El [orden de las prolongaciones](ORDEN_HUELLAS.md) garantiza que en una componente cualquier lista finita de prolongaciones tiene una que cubre sus huellas. Puede cambiar con el plazo. El [control de prolongaciones](CONTROL_PROLONGACIONES.md) ya distingue 4088 mínimos para los que otro lado de la componente consigue un contacto que el propio mínimo pierde. La prueba siguiente es más exigente con el destino. Pide que el código distinguido de la hoja sea menor. En el [corte de altura 21](INDUCCION_IMPARES.md#comparación-por-lado), de 62 522 mínimos nuevos pendientes sólo 1379 eran izquierdos. Esa distribución finita orienta dónde empezar. Las obligaciones izquierdas se conservan.

## Comparación para elegir ruta

En positivos, T divide el par por dos y envía al impar a (3x+1)/2, incluso tras 1. Las fechas cuentan pasos de T desde cero. En la [red](RED_HUELLAS.md), xₖ=9k+2 e yₖ=81k+20 tienen códigos 2k y 2k+1. Se admiten k<L y fechas 0…H. Un derecho es elegido si k es 3, 5 o 7 módulo 8.

Usar el [paquete de mínimos](RELEVO_PORTATIL.md#datos-individuales-sin-repetir-los-censos) para h=13…18, las mismas alturas que en [Primer código](PRIMER_CODIGO.md#pendientes-de-la-ampliación-conjunta). Fijar L=2^(h+1), H=⌊6h/5⌋. Un voto por mínimo elegido derecho w=2p+1 en [L,2L) al corte inicial. Sólo se amplía el plazo a H+5. Se conservan los 22 158 votos, incluidos los que siguen sin descenso. No se supone independencia entre alturas.

| Qué se observa en las cinco fechas adicionales | Mínimos |
|---|---:|
| La red completa alcanza algún elegido menor | 7011 |
| Desde w aparece una hoja de código distinguido menor | 4790 |
| Desde algún lado de la componente inicial de w aparece tal hoja | 5208 |
| Algún derecho elegido y_q con q<p visita 72p+17 | 29 |
| Cumplen las dos filas anteriores | 6 |
| Descienden en la red y quedan fuera de ambas reglas | 1780 |

**La componente aporta 418 casos sobre la búsqueda desde w.** La visita concreta añade otros 23 sobre esos 5208. Por eso la conservaría como complemento. Los 1780 restantes son descensos acreditados por otras vías. Quedan además 15 147 votos sin descenso en la ampliación. Estas cuentas sirven para escoger ejemplos. No dan una tasa de persistencia de ningún mínimo fijo.

El [control](control_revision_ruta.py) agrupa por el sumidero inicial, recupera el mínimo final mediante las raíces y contrasta los totales antes de filtrar por lado con el [calendario](ventana_exacta_20261216.txt). Calcula las visitas de dos maneras, desde la fecha H+1 guardada y desde cero para todos los visitantes derechos elegidos. La cuenta de hojas es la columna «directo» de [Entradas a la base](ENTRADAS_BASE.md) restringida a mínimos derechos. El criterio de las 4088 componentes admite también una hoja de código grande que toque otra componente con un elegido menor.

## Un caso de los 418

Con L=16 384 y H=15, la componente de 18 287 consta de ese código y 30 859. El primero sale de 740 603 y en cuatro pasos de T llega a 1 249 769, origen del segundo. Desde allí bastan 17 pasos para que una de las hojas sea 33 403, de código elegido 11 134. Se puede empezar el segundo recorrido en su fecha cero. Desde 18 287 la primera hoja propia de código menor aparece en la fecha 21, fuera de la ventana que termina en 20. El plazo 17 es suficiente para el enlace por la red.

Para comprobar si se conservan los dos enlaces a la vez, tomar t entero no negativo y fijar

```
p =  9143 + 2^37 t
q = 15429 + 27·2^33 t
k =  5567 + 8·3^21 t
z = 3^17 t
```

Los [criterios de elección](INDUCCION_IMPARES.md) se cumplen para 2k < 2p+1 < 2q+1. Los residuos de k,p,q módulo 8 son 7,7,5 y k no es 2 módulo 9. En [Lean](ContrasteRuta.lean), `indices` prueba estas condiciones y `relevo` prueba T⁴(yₚ)=y_q, T¹⁷(y_q)=563033+65536z y T³⁰(y_q)=xₖ.

Desde la segunda igualdad se llega a la hoja por estas [bajadas](TERMINALES_HUELLA.md#qué-se-conserva), que no consumen fechas de T en la red.

```
  563033 + 65536z
D 422275 + 49152z
V 211137 + 24576z
D 158353 + 18432z
D 118765 + 13824z
D  89074 + 10368z
P  44537 +  5184z
D  33403 +  3888z
```

Cada D aplica (3a+1)/4 a un a≡1 módulo 4. P divide un par por dos. V lleva al impar a (a−1)/2, pues a+1=4(105569+12288z) y F(a)≡1 módulo 4. El último valor s=6k+1 es 7 módulo 12 y s+1=4(8351+972z), con F(s)≡3 módulo 4. Es terminal. Desde xₖ se llega al mismo s inmediatamente por R, que da (2xₖ−1)/3. Con L>q y H≥17 se obtienen así los dos enlaces.

**Límite del ejemplo.** También se tiene T³⁴(yₚ)=xₖ<yₚ. Para t≥1 la altura propia h=⌊log₂ p⌋ es al menos 37 y H≥44. Entonces ya basta el recorrido propio, incluso si q queda fuera del bloque. La progresión conserva el camino, pero sólo el caso inicial muestra una ganancia en esta ventana.

## Dos controles de la vía complementaria

Aplicar el mecanismo del [atajo derecho](ATAJO_DERECHO.md#un-enlace-desde-un-índice-menor). Si q<p y Tᵈ(y_q)=72p+17, la bajada D desde allí y la bajada R desde yₚ dan ambas 54p+13. Basta cualquiera de las hojas de ese valor. El contacto usa fechas d y cero, con L=p+1 o mayor. La visita ordinaria a yₚ ocurre en d+3, pasando por 108p+26 y 54p+13.

| p | q | d | Impares antes de d | 72p+17 en t=0 |
|---|---|---:|---:|---:|
| 192+243t | 101+128t | 4 | 3 | 13 841 |
| 14 853+531 441t | 14 653+524 288t | 16 | 10 | 1 069 433 |

En cada fila t es el **mismo entero no negativo** en las dos columnas. Se comprueban la fecha y el peso w en t=0. El aumento de y_q es 2ᵈ·648t. Por [Reinicios.alzar](Reinicios.lean), el sitio tras d pasos aumenta en 3ʷ·648t, exactamente lo que aumenta 72p+17. El índice q sigue siendo menor y es 5 módulo 8. Para contar obligaciones derechas se restringe p a sus tres restos elegidos.

En ambas filas p≡3 módulo 27. En el [criterio de la fuente](FUENTE_ENTRANTE.md#cuándo-sirve) resulta a=0 y Q≡25 módulo 27. Quedan fuera de las 502 clases del visitante distinguido. En efecto, su índice izquierdo (Q−1)/3 es mayor que p y no admite representación derecha. El visitante alternativo pasa por ese origen exterior 48p+11 un paso antes de la marca en los dos ejemplos iniciales. Los índices admitidos limitan los orígenes de la red, no los valores visitados. La red completa ya admite estos caminos cuando el plazo alcanza d.

## Qué cambia para el código 29 707

En la segunda fila, t=0. El lado y₁₄₆₅₃=1 186 913 llega en 16 pasos a 1 069 433. Comparte el valor 802 075 por bajadas con y₁₄₈₅₃=1 203 113. En la fecha 19 visita ese mismo origen derecho.

El [control local](control_revision_ruta.py) reconstruye la componente completa para L=16 384 por incidencias de hojas y coteja H=15 con la tabla histórica `base13`.

| H | Códigos de la componente | Mínimo elegido |
|---:|---|---:|
| 15 | 21 149, 29 707 | 29 707 |
| 16 | 21 149, 29 307, 29 707 | 29 307 |

El código 21 149 se omite por la regla de elección. El primer descenso de valor del entero 1 203 113 ocurre en el paso 2. La [primera hoja propia de código menor](PRIMER_CODIGO.md) aparece en el 42. La fecha 16 responde a la pregunta de conexión en la red. El cambio de veredicto entre 15 y 16 se comprobó para este origen. La fórmula general da un plazo suficiente.

## Condición para seguir

En los 418 casos, identificar el primer lado que sirve y conservar el camino desde w hasta él. Al variar el parámetro, verificar ambas conexiones, la admisión de los índices y el orden estricto de los códigos. Medir la ganancia en el corte propio de cada bloque. Buscar una regla que, al crecer el plazo necesario, dé un elegido menor para mínimos que siguen pendientes. Si sólo aparecen fechas de casos ya cubiertos, volver a los 1780 descensos y contrastar los contactos con [entradas desde otras componentes](ENTRADA_FORZADA.md).

El borde p=3 ilustra por qué hay que conservar esa opción. Los únicos códigos elegidos inferiores a 7 son 0 y 2. Sus orígenes 2 y 11 llegan a 1 sin visitar y₃=263 y luego repiten 1 y 2. Sin embargo, T⁴⁵(263)=T⁴(11)=20. Exigir siempre que el elegido menor pase por el propio origen perdería ese enlace.

Esta revisión propone la comparación y deja ejemplos reproducibles. El alcance global, el solapamiento con todas las reglas y la cobertura de cada mínimo siguen abiertos.

## Reproducción

Desde esta carpeta, con Lean 4.32.2. [ContrasteRuta](ContrasteRuta.lean) comprueba la aritmética, los residuos y las visitas para todo t. La interpretación en la red usa el argumento de las bajadas. Las componentes y las primeras fechas del ejemplo son comprobaciones finitas en Python.

```sh
python3 -B control_revision_ruta.py --paquete minimos_20261216.tar.xz --alturas 13 14 15 16 17 18
directorio=$(mktemp -d)
cp ../raton20261212/Salidas.lean Reinicios.lean ContrasteRuta.lean "$directorio/"
(
    cd "$directorio" || exit 1
    export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2
    lean --version
    for modulo in Salidas Reinicios ContrasteRuta
    do
        lean -j2 -o "$modulo.olean" "$modulo.lean" || exit 1
    done
)
```
