# Gatas y Ratón · Tamaño óptimo de la visitante en la primera fecha

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Adelanto de cuatro](ADELANTO_CUATRO.md) · [Adelanto de cinco](ADELANTO_QUINTO.md) · [Base de datos](VARIACIONES.md) · [Teorema en Lean](MargenOptimo.lean)

**Para cada presupuesto J de 4 a 15, en la primera fecha que admite una visita se puede elegir una visitante menor que el 89,65 % del origen.** La misma fórmula sirve en todos los levantamientos del prefijo. El 89,64 % falla para los doce presupuestos en un mismo ejemplo. El límite es óptimo en diezmilésimas. La [continuación en millonésimas](ROTACION_VISITA.md) afina el corte afín a 896485 y obtiene 459/512 para el supremo físico y el límite superior afín al crecer la fecha. El supremo afín global exacto sigue abierto.

## Qué se optimiza

Aplicamos T(x)=x/2 en los pares y (3x+1)/2 en los impares positivos, continuando después de 1. Sean xᵢ=Tⁱn, yᵢ=Tⁱ(n+1), y pᵢ,qᵢ sus pesos, es decir, las cantidades de entradas impares en [0,i). Se exige xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n hasta H inclusive, con x_H=y_H y p_H=q_H.

Una visita de presupuesto J usa 0<u<n con Tʲu=xᵢ y 0≤j≤min(i,J). Primero se fija **la primera fecha i** que admite alguna visita de ese presupuesto. Recién entonces se minimiza el tamaño. Se escribe B=2ⁱ, r=n mod B. Para el entero Q se pide una sola elección de j,m,b con 0<m<r, 0<b≤B y, para todo t entero no negativo,

    Tʲ(m+bt) = Tⁱ(r+Bt),
    10000(m+bt) < Q(r+Bt).

La garantía universal vale **si y sólo si Q≥8965**. En particular, para todo corte K≤H y cada J de 4 a 15, si hay visita física hasta K existe un certificado afín hasta K. El recíproco usa t=⌊n/B⌋. No se pide que los demás levantamientos conserven el suelo, el techo, la fusión ni la primera fecha.

[MargenVisita.lean](MargenVisita.lean) prueba la transferencia sin restricción adicional de K. [MargenOptimo.lean](MargenOptimo.lean) prueba la optimalidad en la escala entera indicada. Queda pendiente la transferencia sin límite para J=1,2,3. El reloj libre j>i también queda fuera.

## Prueba de la cota superior

### Si la primera fecha de uno coincide con la de cuatro

El [adelanto de cuatro](ADELANTO_CUATRO.md) ya daba la primera marca cuando cuatro llega antes que uno. Falta estudiar qué sucede cuando ambos llegan juntos. Antes de esa fecha i, desde el paso 21, la pareja aún se encuentra en las 157 filas de aquel cálculo. En efecto, todavía no hubo visita de cuatro ni de uno, y la primera marca de cuatro daría una visita si ya hubiese aparecido.

El último paso izquierdo es par. Si fuese impar, por el suelo su imagen sería al menos (3n+1)/2 y no admitiría un origen menor en un paso. La inversa par tampoco mejora el suelo. Por tanto xᵢ≡2 módulo tres y 2xᵢ≤3n.

Se guarda la terna (z,c,t) con z=1+p−q, c=y−3x si z=0 y c=3^(z−1)y−x si z≥1, t=x mod 81. Se recorta la banda de 500x/n por arriba en 750. De las 14 ternas candidatas, siete quedan excluidas por el marco o el encierro al explorar hasta cinco pasos más. Si se fusionase antes, la diferencia normalizada tendría que anularse. [Simultanea.lean](Simultanea.lean) verifica que las únicas posibilidades que quedan son

    (0,7,38), (0,11,5), (0,11,38), (0,11,47),
    (0,11,59), (0,14,47), (1,3,5).

Ninguna aparece en las filas previas. Además, o bien 500xᵢ≤643n o bien t=47. Son condiciones necesarias. Para certificar el primer sitio basta la inversa de un paso en el caso bajo. En el otro sirve una inversa de cuatro que permite mayor margen.

### Por qué el resto mínimo domina a la fecha

Sea i la primera fecha de presupuesto 4≤J≤15. La [primera marca de cuatro](VISITA_CUATRO.md) ocurre en una fecha w≥i porque da una visitante admisible. Si cuatro ya llega en i, se usa el caso anterior o el adelanto de cuatro. De lo contrario, por [primeras visitas](PRIMERAS_VISITAS.md), cinco adelanta a cuatro. En los tres casos no se puede repetir antes de i una pareja formada por la fila (z,c,x mod 27) y el sitio Tᵏr para 21≤k≤i.

* En el caso simultáneo, una repetición se propagaría hasta reproducir la terna terminal en una fecha anterior. El resto módulo 81 del sitio del representante coincide con el de n porque el peso desde 21 es al menos 14. [RestoSimultanea.lean](RestoSimultanea.lean) formaliza el argumento.
* Si cuatro adelanta a uno, i=w y se aplica [la distinción de filas hasta la primera marca](PrefijoVisita.lean).
* Si cinco adelanta a cuatro, la [firma del quinto paso](RestoQuinto.lean) no apareció antes. Ya es imposible repetir el sitio del representante.

Para contar esas parejas se codifican ventanas de paridades izquierdas. [VentanasVisita.lean](VentanasVisita.lean) da un total de 77317 caminos de longitud 18 sin llegar a la marca. Sea a(s) la cantidad que empieza en la fila s. Al añadir una entrada, la suma de las cantidades de sus hijas admisibles es a lo sumo 3a(s)/2. La mayor razón medida es 281/188. Una fila sin caminos tampoco adquiere ninguno al prolongar.

Para 18+k entradas, [VentanaLarga.lean](VentanaLarga.lean) reserva a cada fila ⌊3ᵏa(s)/2ᵏ⌋ posiciones. Caben sus dos ramas disjuntas porque la suma de pisos no excede al piso de la suma. Se escalan de la misma forma los inicios de los intervalos. En longitud 60 la capacidad total es C=1923569466880. El cálculo independiente encuentra 738299543191 caminos. El margen de la codificación evita tener que regenerar la tabla para cada longitud.

La palabra de 60 entradas decide el sitio módulo 2⁶⁰ y la fila aporta el resto módulo 27. Como son coprimos, juntando ese código con el cociente entero por M=27·2⁶⁰ se recupera la pareja completa.

Si i>72, hasta 72 falta la visita de un paso. Por [el control de escala](RestoEscala.lean), r≥6000000000000000000. Si se tuviera 1000000i≥r, cabrían ⌊r/1000000⌋−81 ventanas anteriores a i empezando en 21. Para esos índices k, el [control de altura](UnaLongitud.lean) da 3n Tᵏr≤(3r+k)xₖ y por el techo Tᵏr≤10r. La inyectividad exigiría

    ⌊r/1000000⌋−81 ≤ C (⌊10r/M⌋+1).

La desigualdad falla ya en la cota inferior de r y las pendientes de las cotas lineales mantienen la contradicción. Para i≤72 basta r≥1989627 pues la visita es posterior a 21. [LongitudVisita.lean](LongitudVisita.lean) concluye

    25000i < r en todos los casos,    1000000i < r si i>72.

### Tres inversas en la misma escala

Con X=Tⁱr, la estimación 3n X≤(3r+i)xᵢ da X/r < (75001/75000)·xᵢ/n. El sitio X conserva los restos ternarios necesarios. Para las ramas de la tabla se tiene Dm≤WX y b=W·3^(pᵢ−a), con D=3ᵃ y W=2ʲ. Por 3^pᵢ r≤2ⁱX, también b/B≤WX/(Dr).

| Condición usada | j | m | W/D | Techo de xᵢ/n |
|---|---:|---|---:|---:|
| Simultánea baja, X≡2 módulo 3 | 1 | (2X−1)/3 | 2/3 | 643/500 |
| Cuatro adelanta o simultánea alta, X≡47 módulo 81 | 4 | (16X−23)/27 | 16/27 | 1512821/1000000 |
| Cinco adelanta, X≡20 módulo 81 | 5 | (32X−73)/81 | 32/81 | 1013/500 |

En la última fila, X=81s+20 y m=32s+7. En la segunda, X=27s+20 y m=16s+11. La mayor de las tres cotas de tamaño es

    (16/27) (1512821/1000000) (75001/75000) < 1793/2000.

Así, 2000m<1793r y 2000b<1793B. Sumando la segunda desigualdad multiplicada por t a la primera se obtiene el margen para todos los levantamientos. La identidad de órbitas se comprueba por la fórmula de cada inversa y por Tⁱ(r+Bt)=X+3^pᵢt. Los teoremas `primerSitio`, `todos` y `transferencia` están en [MargenVisita.lean](MargenVisita.lean).

## El ejemplo que descarta 8964

El [origen exacto](MargenEjemplo.lean) tiene 2483 cifras binarias. Su primera fusión ocurre en H=2486 con peso común 1569. La primera visita para cada J entre 4 y 15 está en i=2445, con peso izquierdo 1543. La única preimagen menor en esos quince niveles usa cuatro pasos y cumple

    ⌊1000000u/n⌋ = 896422.

Para localizar el ejemplo, [el control](control_margen_visita.py) busca una pendiente 3ᵖ/2ⁱ compatible con el techo de la marca y con 16·3ᵖ/(27·2ⁱ)>8964/10000. Recorre las paridades hasta la fila (0,11,209 módulo 243) y añade las [41 entradas forzadas](ADELANTO_CUATRO.md#cuando-hi41). La búsqueda sólo propone el entero.

Para comprobarlo, el núcleo recorre los dos sitios, verifica el marco, la primera igualdad y ambos pesos. Antes de 2445 descarta por inversión hasta min(i,5) pasos. La equivalencia de primeras visitas con cinco y quince descarta todo adelanto con el presupuesto mayor. En 2445 invierte los quince niveles y prueba 8964n<10000u para **toda** preimagen en esos niveles. Basta tomar t=⌊n/2ⁱ⌋ para descartar cualquier certificado que prometiera 8964. Python invierte también los quince niveles en cada fecha anterior y comprueba la unicidad de la preimagen menor en 2445.

## Tablas A/B/C/D de Fase 3

Aquí la variable `plazo` de [fase3variaciones](VARIACIONES.md) es el entero Q en diezmilésimas. Se conserva un voto por clase módulo 2ᴴ de primera fusión equilibrada H. Para cada clase se fija la primera fecha de la regla más amplia **antes** de comparar tamaños. No se puede esperar una fecha posterior. La fórmula y la regla adicional se evalúan en ese mismo sitio. A y B son los aciertos de la fórmula con Q=7500 y con el Q indicado. C y D son los aciertos de la unión en ambos cortes. Las preguntas restantes son N−C y N−D.

### Uno frente a cuatro en la primera fecha de cuatro

En `abc_tamano_cuatro` se exige el tamaño indicado a una rama de un paso y se permite después cualquier rama de hasta cuatro.

| H | Q | N | A | B | C | D | Quedan a 7500 | Quedan en Q |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|126|8552|481280|0|194|97|194|481183|481086|
|126|8553|481280|0|194|97|461573|481183|19707|
|126|8907|481280|0|194|97|481229|481183|51|
|126|8908|481280|0|194|97|481280|481183|0|
|126|10000|481280|0|481229|97|481280|481183|0|
|256|8552|7841782021137826515|192754737969660|3802979966296145|1996910682117512|3968435246573997|7839785110455709003|7837813585891252518|
|256|8553|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7510835287418297132|7839785110455709003|330946733719529383|
|256|8907|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7840759048006344660|7839785110455709003|1022973131481855|
|256|8908|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7841782019319678267|7839785110455709003|1818148248|
|256|8926|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7841782019319678267|7839785110455709003|1818148248|
|256|8927|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7841782021137826515|7839785110455709003|0|
|256|8965|7841782021137826515|192754737969660|3802979966296145|1996910682117512|7841782021137826515|7839785110455709003|0|
|256|10000|7841782021137826515|192754737969660|7840759048006344660|1996910682117512|7841782021137826515|7839785110455709003|0|

En H=126, al pasar de 8552 a 8553 la fórmula sigue en 194 clases mientras la unión gana 461379. En H=256, de 8926 a 8927 se resuelven las últimas 1818148248 clases sin aumentar los aciertos de la fórmula.

### Cuatro frente a cinco en la primera fecha de cinco

En `abc_tamano_cinco` se pide primero una rama de hasta cuatro pasos. Si el quinto se adelantó, con cuatro aún no hay visita en la fecha fijada.

| H | Q | N | A | B | C | D | Quedan a 7500 | Quedan en Q |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|126|8552|481280|96|192|96|6771|481184|474509|
|126|8553|481280|96|461571|96|468150|481184|13130|
|126|8907|481280|96|474677|96|481256|481184|24|
|126|8908|481280|96|474701|96|481280|481184|0|
|126|10000|481280|96|474701|96|481280|481184|0|
|256|8552|7841782021137826515|1856328632014452|3711113381313384|1870606746737340|114430669120671352|7839911414391089175|7727351352017155163|
|256|8553|7841782021137826515|1856328632014452|7510577965553036519|1870606746737340|7621297521292394487|7839911414391089175|220484499845432028|
|256|8907|7841782021137826515|1856328632014452|7730581066767732491|1870606746737340|7841300622507090459|7839911414391089175|481398630736056|
|256|8908|7841782021137826515|1856328632014452|7731062465032830659|1870606746737340|7841782020772188627|7839911414391089175|365637888|
|256|8926|7841782021137826515|1856328632014452|7731062465032830659|1870606746737340|7841782020772188627|7839911414391089175|365637888|
|256|8927|7841782021137826515|1856328632014452|7731062465398468547|1870606746737340|7841782021137826515|7839911414391089175|0|
|256|8965|7841782021137826515|1856328632014452|7731062465398468547|1870606746737340|7841782021137826515|7839911414391089175|0|
|256|10000|7841782021137826515|1856328632014452|7731062465398468547|1870606746737340|7841782021137826515|7839911414391089175|0|

En H=256, al pasar de 8926 a 8927 suben ambas coberturas en 365637888. Esas últimas clases ya tenían una rama de cuatro en la fecha de cinco, pero la rama necesitaba más tamaño.

### Cuánto hace falta para cerrar cada censo

La última columna de cada presupuesto cuenta las clases que todavía quedan pendientes una diezmilésima por debajo del mínimo.

| H | Q mínimo para J=4 y J=5 | Exigen Q con J=4 | Exigen Q con J=5 |
|---:|---:|---:|---:|
|80|8553|6|6|
|88|8553|46|46|
|107|8788|13|8|
|126|8908|51|24|
|145|8908|4590|2160|
|164|8908|381786|179664|
|172|8908|2943108|1384992|
|191|8908|280024935|131776440|
|210|8927|31506|6336|
|229|8927|2835540|570240|
|248|8927|235853916|47431296|
|256|8927|1818148248|365637888|

El máximo de estas doce poblaciones es 8927. El ejemplo de 2445 muestra por qué dicho máximo no se puede extrapolar a todos los H.

## Control de las mediciones

[Márgenes de Fase 3](margenes_fase3.py) lee el árbol de `fase3firmas` en [afirmaciones.db](../../afirmaciones.db). Al regenerar la base parte de [las mismas firmas versionadas](firmas_20261214.jsonl). Conserva los caminos y sus multiplicidades. Las dos proyecciones se calculan al cargar la serie y al pedir detalles al lector.

Para cada rama inversa con a impares y j pasos, el coeficiente b queda forzado. Incluso si se permitiese que la paridad de la visitante cambie entre levantamientos, comparar t=0 con t=2ʲ obliga a 3ᵃb=2ʲ·3ᵖ. La ganancia máxima 3ᵃ/2ʲ se determina invirtiendo desde xᵢ módulo 243. El cociente b/B da una condición necesaria. No puede igualar Q/10000 porque su denominador reducido es 2^(i−j) y aquí i>21, j≤5. Al redondear al entero siguiente se comprueba además la desigualdad estricta con el factor de coste 3r/(3r−i). Para ello basta el resto exacto hasta 72 y su cota inferior después. El valor interno 10001 indica que la regla no sirve ni con Q=10000.

La [comprobación independiente](control_margen_visita.py) añade cifras altas del origen a ambos sitios, invierte por clases módulo 2ʲ y compara directamente tanto m/r como b/B. Cuenta las continuaciones a cada primera fusión y contrasta todos los histogramas y los 600 cortes con SQLite. La [salida](evidencia_margen_visita.txt) conserva los extremos. Estos censos son conteos exactos en Python. La garantía y el contraejemplo en la escala de diezmilésimas están formalizados en Lean.

Desde esta carpeta se pueden comprobar las mediciones y explorar un testigo de las últimas clases.

```sh
python3 -B control_margen_visita.py --base ../../afirmaciones.db --hasta 256
python3 -B consultar.py --abcd --serie abc_tamano_cuatro --indice 256
python3 -B consultar.py --abcd --serie abc_tamano_cinco --indice 256
python3 -B consultar.py --serie abc_tamano_cuatro --indice 256 --plazo 8926 --detalle --resto 108250340772453336247287962934003292689942664076283
```

En ese último prefijo hay 57708 continuaciones. El recuento de la tabla agrega todos los prefijos con la misma decisión. Después de [AdelantoCuatro](AdelantoCuatro.lean), el orden de compilación es Simultanea, RestoSimultanea, VentanaLarga, LongitudVisita, MargenVisita, MargenEjemplo y MargenOptimo. Lean 4.32.2 comprueba `lista` y `fusion` sin axiomas. Los `#print axioms` del resto usan como máximo propext, Classical.choice y Quot.sound.

**Siguiente pregunta.** Con J=1, separar las primeras visitas simultáneas de resto 47 de las que ocurren después de una visita de cuatro. El caso simultáneo de altura baja ya admite un certificado de un paso. En los otros casos hay que decidir si puede ocurrir (2Tⁱr−1)/3≥r aun cuando (2xᵢ−1)/3<n.
