# Gatas y Ratón · Calendario de un paso y levantamiento cero

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Rotación](ROTACION_VISITA.md) · [Transferencia](ESCALA_PREFIJO.md) · [SQLite](VARIACIONES.md)

**Se puede decidir cuándo cabe una primera visita de un paso sin conocer el origen.** Para fechas i≥384 realizables con orígenes arbitrariamente grandes, basta una comparación de potencias. Once intervalos dan el menor tiempo adicional posible hasta la fusión. El peor plazo es exactamente **47 pasos**. Hay infinitas fechas que lo exigen.

La misma clasificación vale para orígenes n≥2ⁱ si se incorpora la estimación de Rhin usada en Ocelotas. Con esa premisa, la única excepción posible a la transferencia de un paso es el levantamiento cero. Se acota su frecuencia por fecha, sin suponer que exista una excepción.

La [ley conjunta posterior](FECHAS_JUNTAS.md#si-sólo-se-fija-uno) decide también las fechas anteriores. Desde i=83 basta la fase para la existencia y desde 123 se aplica la misma fórmula del mínimo. Incluye todos los n hasta i=1617915882.

## Qué pregunta se responde

Se usa T(x)=x/2 en pares, (3x+1)/2 en impares positivos, continuando tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1), pⱼ y qⱼ las entradas impares de ambos lados en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n hasta H inclusive, con x_H=y_H y p_H=q_H. Puede tomarse la primera fusión. La primera visita de presupuesto uno ocurre en la menor fecha i≤H con 0<u<n y T(u)=xᵢ. La fecha cero está excluida por el reloj j≤i y una visita de cero pasos es imposible por el suelo.

Se fija i y se pregunta si **existen** orígenes con esa primera fecha y H−i≤d. El mínimo de d recorre todos los orígenes de la población indicada. Un origen individual puede tardar más.

* **Población ilimitada.** Se piden ejemplos con n arbitrariamente grande a i y d fijos. El criterio siguiente vale sin premisas externas.
* **Levantamientos positivos.** Se pide algún ejemplo con n≥2ⁱ. El criterio vale con la premisa entera de Rhin. Hasta i=4096 se comprobó directamente la desigualdad entera necesaria.
* **Ampliación posterior.** El [reloj de cuatro](RELOJ_CUATRO.md#por-qué-se-pueden-usar-las-pendientes) incluye también los n<2ⁱ en la clasificación de uno para 384≤i≤1617915882, sin premisa externa. Para n<2ⁱ, si hay visita de un paso, el propio n es el resto mínimo y la transferencia es inmediata.

## Las once ventanas

Para i≥384 se exige que haya un entero p con

    1 < S = 3ᵖ/2ⁱ < 3/2.

Hay a lo sumo uno. Si existe, el mínimo d es el **primer** elemento de la tabla que cumple

    1 < S · 3ᵃ / 2^(d−4) < 17/16.

| d | 4 | 22 | 25 | 28 | 31 | 33 | 36 | 39 | 41 | 44 | 47 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| a | 0 | 11 | 13 | 15 | 17 | 18 | 20 | 22 | 23 | 25 | 27 |

Así, i=946 da p=597 y S≈1,166845. Se realiza con H=993 y no con H≤992 en las dos poblaciones. [CuarentaSiete.lean](CuarentaSiete.lean) da además un descarte directo, independiente de Rhin. Para cualquier primera visita de uno con n≥2⁵² y 1166n≤1000xᵢ≤1167n, se tiene i+47≤H. La [marca obligada](UnaVisita.lean) debe caer como máximo en H−4 y no puede preceder a la visita. Si H−i≤46, el recuento de pesos para las 43 distancias de 0 a 42 deja sólo 16. El cierre desde las filas compatibles con la altura y xᵢ≡2 módulo tres excluye esa distancia.

La frecuencia natural de las fechas admisibles es log(3/2)/log 3. El exponente p es el techo de i log 2/log 3 y log S/log 3 recorre una rotación irracional. Se aplica la [prueba por rejillas](ROTACION_VISITA.md#cómo-elegir-la-salida). El intervalo abierto (1166/1000,1167/1000) pertenece al tramo que exige 47 y tiene longitud logarítmica positiva.

## La visita en los levantamientos

Se fijan ahora n,H y la primera fecha i del origen. Sean B=2ⁱ, r=n mod B, X=Tⁱr, p=pᵢ y

    m=(2X−1)/3,    b=2·3^(p−1),    Δ=B−b.

Por el suelo la única preimagen menor es la impar. Se tiene i>21, xᵢ≡2 módulo tres y 2xᵢ<3n. El [prefijo inicial](PrefijoVecinas.lean) da p≥14, de modo que X conserva el resto necesario. La pendiente 3ᵖ/2ⁱ está por debajo de 3/2 y Δ>0. Para todo t natural,

    T(m+bt) = Tⁱ(r+Bt),
    m+bt < r+Bt   ⇔   m−r < Δt.

[UmbralUno.lean](UmbralUno.lean) prueba que hay certificado afín hasta i si y sólo si m<r. Una fórmula anterior daría una visita anterior en el propio n. En la fecha i, X≥r descarta la rama par para el levantamiento cero. La comparación 3nX≤(3r+i)xᵢ implica

    3m+1 < 3r+i.

En particular, si falta el certificado, el primer t que da visitante menor es 1+⌊(m−r)/Δ⌋. Para toda fecha, incluyendo las muy grandes, [el coste en el representante](CostoEscala.lean) da

    (3r−i) B m ≤ 3r b r.

Por tanto 3rΔ>iB basta para certificar m<r. [AlturaUmbral.lean](AlturaUmbral.lean) también lo prueba sustituyendo r en esta condición suficiente por cualquier resto de menos cifras.

### La premisa de Rhin y su alcance

Se usa exactamente la interfaz `RhinDesde 2` de [Ocelotas](../cst20260930/OcelotasRhin.lean). Para k≥2 y 3ᵃ<2ᵏ≤2·3ᵃ se pide 3ᵃ≤(2ᵏ−3ᵃ)k¹⁴. La [auditoría del original, p. 160, ecuación 7](../cst20260930/revision_rozier_20261016/REVISION.md) y la [exposición de Waldschmidt](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106) documentan la cota externa |k log 2−a log 3|≥k^(−13,3) en el caso usado. Se relaja el exponente a 14 y se aplica exp(x)−1≥x. El caso 2ᵏ>2·3ᵃ da la misma desigualdad entera trivialmente. Lean recibe la premisa, sin asumirla como axioma añadido.

Con G=(i−1)¹⁴ resulta (G+1)b≤GB. Si falla la transferencia, necesariamente

    i > 1617916032,     3r ≤ (G+1)i.

La primera cota es [el resultado anterior](TransferenciaEscala.lean), que no necesita Rhin. La segunda usa la cota de coste. Desde i=384 se tiene (i¹⁴+1)i<2ⁱ, luego Δ≥B/(G+1)>i. En particular **m+bt<r+Bt para todo t≥1**. La fórmula puede fallar únicamente para t=0. Esto no resuelve si algún prefijo admisible presenta ese fallo.

## Por qué las once ventanas son necesarias

Para una trayectoria con i≥384 y H−i≤47 sólo usaremos las fechas desde i−16 hasta la marca obligada w≤H−4. Allí w≥i. Sea Wⱼ=3^(pⱼ)/2ʲ. La condición del techo obliga a Wⱼ<17/2 y, si qⱼ=pⱼ+1, a Wⱼ<17/6. La igualdad con esos extremos es imposible por factorización. En ese tramo se tiene también

* Wⱼ>1 por el suelo,
* Wⱼ>3/2 si j<i y xⱼ≡2 módulo tres, por ausencia de visita,
* Wᵢ<3/2, con última entrada par y xᵢ≡2 módulo tres.

Para n arbitrariamente grande, se elige una palabra de paridades de longitud H que se repita para n arbitrariamente grande. Hay sólo finitas palabras y plazos en este problema. Las alturas divididas por n tienden a las pendientes y ninguna de éstas puede valer 1 o 3/2 en las fechas consideradas.

Para n≥2ⁱ con la premisa de Rhin, el [control de altura](AlturaUmbral.lean) justifica las dos primeras cotas inferiores. En efecto, (3n−j)xⱼ≤3nWⱼ. En la comparación con 1 se separan 3^(pⱼ) y 2ʲ, y con 3/2 se separan 3^(pⱼ−1) y 2^(j−1). Basta (j¹⁴+1)j<3n para que el término aditivo no pueda compensar la separación de las pendientes. La desigualdad se cumple para j≤i+43. Basta observar que 2(i+43)¹⁵<2ⁱ desde 384, por sustitución inicial y porque ((i+44)/(i+43))¹⁵<2. Hasta i=4096, el [control](control_calendario_uno.py) prueba directamente la desigualdad de separación para cada k de 2 a 4139 tomando la mayor potencia de tres menor que 2ᵏ.

### Exclusión por los dos extremos del recorrido

Se guardan z=1+pⱼ−qⱼ, c=yⱼ−3xⱼ si z=0 y c=3^(z−1)yⱼ−xⱼ en otro caso, t=xⱼ mod 81. [UnaMarca.lean](UnaMarca.lean) sitúa cada fecha desde 21 hasta justo antes de w en una de [190 filas](UnaDatos.lean). En w se llega a (0,2,59) con W_w≤532/500.

1. En i−16 se admiten las 190 ternas, usando sólo los límites de pendiente anteriores. Con la paridad izquierda a, la derecha es (a+c) mod 2, el resto pasa a 41(3ᵃt+a) mod 81 y la pendiente se multiplica por 3ᵃ/2. Se avanza 16 veces. Sólo se permite llegar a la marca en el último paso. En éste se pide paridad cero, resto 2 módulo tres y pendiente inferior a 3/2.
2. Desde la marca se retrocede, partiendo de (1,532/500) para la pendiente. El extremo 532/500 es imposible por sus factores primos. Se admite cualquier transición entre los pares (z,c) de las filas, incluso si los restos posteriores a i no concuerdan. Para cada paridad se invierte la pendiente multiplicando por 2/3ᵃ y se recorta por suelo y techo.
3. Tras d−4 retrocesos, se intersectan los intervalos con los del paso 1 por pareja (z,c) y se acumulan los resultados de todos los plazos menores. Esta relajación contiene todas las posibilidades físicas. Para d de 4 a 47 coincide exactamente con la unión de las ventanas de la tabla hasta d. Los intervalos abiertos se unen sólo si se solapan.

El cálculo es finito con fracciones. Todavía hace falta probar que cada posibilidad está ocupada.

## Construcción y cantidad de clases

Se reutilizan los bloques U y D de [la rotación](ROTACION_VISITA.md#una-construcción-para-los-dos-extremos), de longitudes 19 y 27 y pesos 12 y 17. Se escribe α=3¹²/2¹⁹, β=3¹⁷/2²⁷, R=17/16. Tras U y en cada retorno al mismo estado (0,7,37 módulo 81) la pendiente pertenece al intervalo [βR/α,R). Se toma U si la próxima subida queda por debajo de R y D en otro caso. La primera U se cuenta como primer bloque.

En [rutas_minimas.txt](rutas_minimas.txt) hay 74 parejas de palabras binarias. La primera lleva desde ese estado hasta la visita y la segunda hasta la fusión. El control determina en qué intervalo abierto sirve cada pareja, con los siguientes pasos.

* Se propagan z,c y el resto módulo tres. Se exige c>0 hasta el final y z=1,c=0 al terminar. Si hubiera igualdad física con pesos distintos antes de H, esa diferencia persistiría. El cierre obtenido es la primera fusión.
* Para cada prefijo se divide el suelo y el techo por el factor de pendiente relativo y se intersectan las restricciones sobre la pendiente de entrada. Ante un resto 2 módulo tres anterior a la visita, se exige pendiente superior a 3/2. En el sitio prescrito se exige ese resto y pendiente inferior a 3/2. Se pasa el intervalo resultante a la escala S de la visita.
* Para cada d, la unión de los intervalos de las rutas de cierre de longitud a lo sumo d coincide con la cota necesaria obtenida hacia atrás. Para d=47 la unión da (1,3/2).

Falta sincronizar la fecha exacta. Sea P la palabra que lleva a la visita, de longitud a lo sumo 363 y peso e. Quedan por producir v=i−|P|≥21 pasos de peso a=p−e. La pendiente de entrada W=3ᵃ/2ᵛ está en el intervalo abierto (βR/α,R). El número de bloques que se debe tomar es

    k=8a−5v,      W⁸=(243/256)ᵛ · 3ᵏ.

Como W>1, k es positivo. Cada U o D aporta exactamente una unidad a 8a−5v. Tras k bloques, el cociente entre la pendiente producida y la deseada es una potencia entera de α/β=256/243. En efecto, las diferencias de peso y longitud cumplen 8Δa=5Δv. Como ambas pendientes están en el mismo intervalo semiabierto de razón α/β, son iguales. La factorización recupera v y a por separado. Se tienen al menos dos bloques pues v≥21. Así el comienzo de 21 cifras está cubierto por [las visitas iniciales](CortaInversa.lean).

La palabra completa fija una clase módulo 2ᴴ. En todos sus levantamientos suficientemente altos se cumplen las restricciones estrictas de pendientes. Se obtiene la primera visita en i con las condiciones exigidas, sin requerir que el representante mínimo cumpla el marco.

### Qué parte podría perder la transferencia

Se toma un voto por resto r módulo 2ⁱ que admita la primera fecha i para algún n≥2ⁱ en el marco. H puede variar. Para cada fecha admisible i≥384 hay al menos

    2^max(0,⌊(i−407)/330⌋)

restos distintos. Cuando 1/β<W<R/α, los dos próximos bloques de la regla son UD y también se pueden usar DU. Ambas alternativas vuelven a la misma pendiente y estado, sin visitas intermedias. En efecto, una bajada inicial deja la altura por encima de 1 y una subida inicial deja suficiente altura para la bajada. Dentro de 15 posiciones sucesivas siempre se entra en ese intervalo abierto. Se verifica propagando [βR/α,R], conservando sólo W≤1/β en la subida y W≥R/α en la bajada. Al paso 15 el conjunto está vacío, incluso incluyendo los extremos.

Los pares elegibles no se superponen y cada cambio es independiente. Entre los bloques segundo y penúltimo hay al menos ⌊(k−2)/15⌋ comienzos elegibles. De (256/243)²²>3 y W⁸>1 se obtiene 22k>v≥i−363. Cada elección distinta cambia la palabra hasta i, por tanto también el resto r.

Con la premisa de Rhin, entre esos restos y todos los demás admisibles pueden fallar a lo sumo ⌊i((i−1)¹⁴+1)/3⌋ por la restricción sobre r. La proporción de excepciones es **a lo sumo 2^(−⌊i/331⌋)**. Hasta 1617916032 no hay excepciones. Para fechas mayores, 15 log₂ i≤i/10⁶ desde 2³⁰, por intervalos diádicos, y ⌊(i−407)/330⌋−⌊i/331⌋≥i/109230−3>i/10⁶. La cota es condicional a la población de restos de cada fecha. No demuestra que el conjunto excepcional sea vacío.

## Tablas A/B/C/D de Fase 3

En [afirmaciones.db](../../afirmaciones.db), `fase3variaciones` guarda los cortes y `fase3abcd` los cruces. A y B cuentan la regla anterior en el corte inicial y en el modificado. C y D cuentan la unión en ambos cortes. En estas dos series, `fase3clases.resto` identifica la fecha i. No es un voto por cada continuación de la palabra.

### Plazo para fusionar después de la visita

En `abc_calendario_uno` el índice es el máximo i, empezando en 384. Sólo entran fechas con S en (1,3/2). Se conserva el [primer catálogo de 64 rutas](rutas_visita.txt), elegido por cobertura total a 47. Se añade el catálogo de 74, elegido por plazo mínimo. El corte inicial es d=4. Queda una pregunta si no se ha conseguido la primera visita con H≤i+d.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|22|47|6|6|6|8|41|39|
|512|41|47|6|45|6|45|41|2|
|512|46|47|6|46|6|46|41|1|
|512|47|47|6|47|6|47|41|0|
|1100|22|264|37|37|39|48|225|216|
|1100|41|264|37|254|39|258|225|6|
|1100|46|264|37|259|39|261|225|3|
|1100|47|264|37|264|39|264|225|0|
|4096|22|1370|190|190|207|253|1163|1117|
|4096|25|1370|190|380|207|460|1163|910|
|4096|28|1370|190|570|207|667|1163|703|
|4096|31|1370|190|700|207|797|1163|573|
|4096|33|1370|190|877|207|974|1163|396|
|4096|36|1370|190|1054|207|1151|1163|219|
|4096|39|1370|190|1231|207|1328|1163|42|
|4096|41|1370|190|1308|207|1342|1163|28|
|4096|42|1370|190|1308|207|1342|1163|28|
|4096|44|1370|190|1339|207|1356|1163|14|
|4096|45|1370|190|1339|207|1356|1163|14|
|4096|46|1370|190|1339|207|1356|1163|14|
|4096|47|1370|190|1370|207|1370|1163|0|

Con índice 4096 hay 1370 fechas admisibles y 2343 fuera del intervalo. En d=22 las rutas iniciales todavía cubren 190. El nuevo cálculo añade 63, de las cuales 17 ya se ganaban a cuatro pasos. En d=46 quedan exactamente 14. Las fechas que exigen 47 son 461, 862, 946, 1431, 1515, 1916, 2000, 2485, 2569, 2970, 3054, 3539, 3623 y 4024. Se comprueba directamente una pareja de enteros de la clase para cada una de las 1370 fechas, siguiendo ambas órbitas y buscando la primera visita antes de aceptar el testigo.

### Cifras del origen para asegurar la transferencia

`abc_umbral_uno` usa las 39258 ramas leídas de `fase3ramas` en los seis H del [censo de plazos](PLAZOS_FUSION.md). El índice es H, el voto es por fecha i presente y para cubrirla se exige certificar todos sus prefijos. Se parte de cero cifras del origen y se usa rₗ=n mod 2^min(i,l). Se conocen i y p. Se comparan dos condiciones suficientes,

    regla anterior      3rₗ > i((i−1)¹⁴+1),
    regla adicional     3rₗ(2ⁱ−2·3^(p−1)) > i·2ⁱ.

La cota de separación empleada en la primera condición se comprueba en cada rama del censo. Una pregunta aquí significa falta de certificado con esa información y esas desigualdades.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|126|6|6|0|0|0|1|6|5|
|126|8|6|0|0|0|4|6|2|
|126|12|6|0|0|0|6|6|0|
|126|160|6|0|0|0|6|6|0|
|145|6|21|0|0|0|1|21|20|
|145|8|21|0|0|0|14|21|7|
|145|10|21|0|0|0|19|21|2|
|145|12|21|0|0|0|21|21|0|
|145|108|21|0|1|0|21|21|0|
|145|160|21|0|7|0|21|21|0|
|164|6|31|0|0|0|1|31|30|
|164|8|31|0|0|0|19|31|12|
|164|9|31|0|0|0|25|31|6|
|164|10|31|0|0|0|28|31|3|
|164|11|31|0|0|0|28|31|3|
|164|12|31|0|0|0|31|31|0|
|164|112|31|0|1|0|31|31|0|
|164|128|31|0|13|0|31|31|0|
|164|160|31|0|13|0|31|31|0|

Para H=164 hay 3002584711 clases con τ₁=τ₄ y 381786 con τ₁>τ₄. Entre las 31 fechas distintas, con once cifras faltan tres y con doce se cubren todas. Se puede comprobar el salto con el prefijo forzado 1989627. Al pasar de once a doce cifras, el resto sube de 1019 a 3067. Los tres umbrales pendientes caen dentro de ese intervalo.

| Fecha i | Peso p | Menor entero que supera iB/(3Δ) |
|---:|---:|---:|
|66|42|1931|
|112|71|1043|
|131|83|1927|

Esto mide la fuerza de la desigualdad dados i y p. El prefijo forzado de 21 cifras ya determina esas doce, así que no se está midiendo cuántas cifras hacen falta para descubrir la fecha.

## Controles y límite

Desde esta carpeta se puede reproducir el [lote](calendario_uno_20261214.jsonl) y la [evidencia](evidencia_calendario_uno.txt) con el [control](control_calendario_uno.py).

```bash
python3 -B control_calendario_uno.py --cortes 512 1100 4096 --fisico 4096 --salida calendario_uno_20261214.jsonl
```

Las pruebas de las 74 rutas, del catálogo anterior y de la igualdad de intervalos para cada corte usan enteros y fracciones en Python. La construcción en todas las fechas, la estimación de multiplicidad y la ley de frecuencias son pruebas escritas. En Lean 4.32.2 se compila [UmbralUno](UmbralUno.lean) tras MargenVisita y luego [AlturaUmbral](AlturaUmbral.lean) y [CuarentaSiete](CuarentaSiete.lean). Los `#print axioms` de `tabla16` y `reloj` no dan axiomas y los restantes sólo usan propext, Classical.choice y Quot.sound. La separación externa es argumento explícito de los resultados que la necesitan. El [control del representante mínimo](CUPO_RESTO.md) amplía la transferencia desde t=0 hasta 2⁴⁰⁹⁶ y deja abierta la extensión universal.

La obstrucción pendiente debe buscarse en los restos pequeños permitidos por la cota. Una repetición de un sitio del representante no basta para descartarlos. Al levantar, las contribuciones 3^(pⱼ)·2^(i−j)t dependen de j y pueden separar los sitios repetidos.
