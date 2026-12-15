# Gatas y Ratón · Las dos firmas del quinto paso

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Primeras visitas](PRIMERAS_VISITAS.md) · [Levantamientos](LEVANTAMIENTOS.md) · [Lean](AdelantoQuinto.lean) · [SQLite](VARIACIONES.md)

**Siempre que el quinto paso adelante la primera visita frente a cuatro, su visitante sirve desde el levantamiento cero.** La fecha y la fusión pueden ser arbitrariamente grandes. En el sitio de la primera visita la izquierda tiene resto **4070 o 4232 módulo 6561** y la derecha vale exactamente seis más. El primer resto por sí solo pierde 48 clases en H=145 a fecha 72.

## Teorema

Usamos el mapa positivo T(x)=x/2 en pares y (3x+1)/2 en impares, incluso después de 1. Sean xᵢ=Tⁱn e yᵢ=Tⁱ(n+1). Los pesos pᵢ,qᵢ cuentan impares en [0,i). Se exige xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n para 0≤i≤H, y en H coinciden sitios y pesos. Basta cualquier fusión equilibrada.

Hasta K≤H hay visita física con presupuesto J cuando Tʲu=xᵢ para algún 0<u<n, 0≤i≤K, 0≤j≤min(i,J). La [versión afín](ESCALA_PREFIJO.md#alcance) exige una sola fórmula con origen positivo menor para toda la clase binaria en i.

Supongamos que hasta K no hay visita física de cuatro pasos o menos. Para cada J entre cinco y quince son equivalentes las tres afirmaciones siguientes.

1. Hay visita física con presupuesto J hasta K.
2. En algún 21<i≤K se cumple xᵢ mod 6561 ∈ {4070,4232} y 500xᵢ≤1013n.
3. Hay visita afín con presupuesto J hasta K.

En la primera fecha i que cumple la visita, pᵢ=qᵢ e yᵢ=xᵢ+6. Tomemos r=n mod 2ⁱ. Hay naturales s,d con

    Tⁱr=81s+20,    pᵢ=d+4,     5i<r,
    32s+7<r≤48s+11,    32·3ᵈ<2ⁱ.

Para todo t natural se tiene

    T⁵(32s+7+32·3ᵈt)=Tⁱ(r+2ⁱt).

La visitante de la izquierda de esta igualdad es positiva y menor que r+2ⁱt. La primera fecha se conserva al pasar de la visita física a la afín. El resultado no afirma que todas las prolongaciones conserven el marco o que cuatro pasos fracasen en todas ellas. La [reducción posterior](ADELANTO_CUATRO.md) trata las primeras visitas en las que cuatro se adelanta a uno. Para J≤15 queda el caso de un paso.

## Demostración

### Dos transiciones entre 319 filas

Por [primeras visitas](PRIMERAS_VISITAS.md#por-qué-basta-mirar-una-rama) se puede reducir J a cinco y descartar fechas hasta 21. En la primera fecha i no basta ningún j≤4. Si la última entrada de la visitante tiene la misma paridad que la entrada de xᵢ₋₁, la inyectividad dentro de esa paridad daría un acierto anterior. Sólo interesa invertir la otra rama.

Las [319 filas previas](CapasDatos.lean) registran z=1+p−q, la diferencia c, el resto de x módulo 6561 y un intervalo entero para 500x/n. Si z=0 se tiene c=y−3x. Si z≥1 se tiene c=3^(z−1)y−x. En cada fila se ensayan ambas paridades izquierdas. Se descartan los pasos incompatibles con la fusión, los que ya admiten un origen menor de hasta cuatro pasos y aquellos cuya otra rama no puede dar una visita de cinco. [FirmaQuinto](FirmaQuinto.lean) verifica el descarte en el núcleo mediante `seguro 5 5`. El [contraste independiente](control_firma_quinto.py) enumera palabras completas y acota cada inversa usando 2ʲx=3ᵃu+C.

| z,c anteriores | Resto anterior | z,c finales | Resto final | Intervalo para 500xᵢ/n |
|---|---:|---|---:|---|
| 2,11 | 1579 | 1,6 | 4070 | [948,1013] |
| 2,11 | 1903 | 1,6 | 4232 | [757,967] |

Ambas entradas izquierdas son pares. La rama inversa nueva cumple 32xᵢ=81u+73. Para xᵢ=81s+20 su origen es u=32s+7. Como 500xᵢ≤1013n, es menor que n. El [recorrido explícito](CINCO_PASOS.md#por-qué-cinco) demuestra la suficiencia aun sin conocer el sitio derecho. Esto permite usar sólo el resto **20 módulo 81** y la misma cota de altura para detectar la primera visita mientras no basten cuatro. Los dos restos módulo 6561 permiten distinguir las formas de llegar a ella.

### Por qué el resto mínimo es grande

Ninguna de las filas activas de las fechas 21 a i−1 lleva uno de los dos restos finales. El peso izquierdo ya es al menos 14 desde 21. Como n y r coinciden en sus primeras i cifras bajas, Tᵏn y Tᵏr tienen igual resto módulo 3⁸ para 21≤k≤i. Si dos Tᵏr se repitieran en ese intervalo, al avanzar hasta i se obtendría el resto final en una fecha anterior. [sinRepetir](RestoQuinto.lean) excluye la repetición sin suponer que la trayectoria de r vaya a descender.

La [marca de cuatro pasos](PrefijoVisita.lean) llega en una fecha posterior a i, pues en i todavía no bastan cuatro. Se pueden usar hasta i los códigos de las [ventanas de 18 entradas](VentanasVisita.lean). Si 5i≥r, para 21≤k≤⌊r/5⌋−19 sería Tᵏr≤10r por el techo y 3n Tᵏr≤(3r+k) Tᵏn. La ventana determina las 18 cifras bajas y la fila fija el resto módulo 27. Las 77317 posibilidades dan como máximo

    77317 (⌊10r/7077888⌋+1) < ⌊r/5⌋−39

códigos, pues r≥1989627. Hay ⌊r/5⌋−39 fechas distintas. Esto contradice la recuperación del valor desde el código. Por tanto 5i<r.

### Paso al prefijo sin acotar K

Escribamos X=Tⁱr. El control anterior da

    1500 X ≤ 1013 (3r+i),     32 X < 81 r.

Como X=81s+20, resulta 32s+7<r. Además, 3^pᵢ r≤2ⁱX implica 32·3^(pᵢ−4)<2ⁱ. Por ello la visitante sigue siendo menor en todos los levantamientos. El origen de cuatro pasos 48s+11 es al menos r porque en n fracasa la misma inversa y r xᵢ≤nX. [deCero](AdelantoQuinto.lean) reúne las desigualdades y la identidad para todo t. Tomar el levantamiento del propio n prueba el sentido inverso de la equivalencia.

## Tabla A/B/C/D de Fase 3

Un voto por clase módulo 2ᴴ de primera fusión equilibrada con el marco del teorema. H queda fijo en cada comparación. Se mueve K, última fecha izquierda admisible. Se buscan firmas desde 22 con 500x≤1013n. Cada regla se aplica en todas las fechas permitidas, incluso después de que la otra haya acertado.

- **Cuatro** permite j≤min(i,4).
- **Parcial** añade a Cuatro la firma 4070.
- **Completa** añade también la firma 4232. Su cobertura coincide con la de cinco a quince pasos.

A y B cuentan los aciertos de la primera regla a fecha 26 y en K. C y D cuentan las uniones en esas fechas. Las preguntas pendientes son N−C y N−D, donde N es el total de la fila. Las tres series son `abc_quinto_4070`, `abc_quinto_4232` y `abc_quinto_total`.

| Par | H | K | N | A | B | C | D | Quedan en 26 | Quedan en K |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Cuatro / Parcial|107|28|6077|0|5844|75|5919|6002|158|
|Cuatro / Parcial|107|45|6077|0|5846|75|5923|6002|154|
|Cuatro / Parcial|145|72|38066522|0|38061050|515110|38063858|37551412|2664|
|Parcial / Completa|126|66|481280|6383|481256|6383|481256|474897|24|
|Parcial / Completa|145|71|38066522|515110|38063858|515110|38063858|37551412|2664|
|Parcial / Completa|145|72|38066522|515110|38063858|515110|38063906|37551412|2616|
|Parcial / Completa|145|73|38066522|515110|38063858|515110|38063906|37551412|2616|
|Parcial / Completa|164|72|3002966497|40894671|3002733385|40894671|3002738297|2962071826|228200|
|Parcial / Completa|164|90|3002966497|40894671|3002931249|40894671|3002936161|2962071826|30336|
|Parcial / Completa|164|91|3002966497|40894671|3002931585|40894671|3002936593|2962071826|29904|
|Parcial / Completa|164|93|3002966497|40894671|3002965057|40894671|3002965297|2962071826|1200|
|Parcial / Completa|164|112|3002966497|40894671|3002966497|40894671|3002966497|2962071826|0|
|Parcial / Completa|256|155|7841782021137826515|107133932312396972|7841782020574989523|107133932312396972|7841782020665655699|7734648088825429543|472170816|
|Parcial / Completa|256|156|7841782021137826515|107133932312396972|7841782020574989523|107133932312396972|7841782020675016211|7734648088825429543|462810304|
|Parcial / Completa|256|174|7841782021137826515|107133932312396972|7841782021055464147|107133932312396972|7841782021078138323|7734648088825429543|59688192|
|Parcial / Completa|256|175|7841782021137826515|107133932312396972|7841782021056247251|107133932312396972|7841782021078995027|7734648088825429543|58831488|
|Parcial / Completa|256|195|7841782021137826515|107133932312396972|7841782021134435027|107133932312396972|7841782021135456595|7734648088825429543|2369920|
|Parcial / Completa|256|196|7841782021137826515|107133932312396972|7841782021137826515|107133932312396972|7841782021137826515|7734648088825429543|0|
|Cuatro / Completa|256|195|7841782021137826515|0|7841782021122946619|107133932312396972|7841782021135456595|7734648088825429543|2369920|
|Cuatro / Completa|256|196|7841782021137826515|0|7841782021137826515|107133932312396972|7841782021137826515|7734648088825429543|0|

En H=107 y 126 la regla parcial coincide con la completa en los cortes medidos. El primer fallo se ve en H=145 a fecha 72. La regla parcial conserva sus 38063858 aciertos al pasar de 71 a 72. La ampliación resuelve 48 de las 2664 preguntas abiertas. Un testigo terminal en la fecha 93 es 43186996465489271683177467. Seis continuaciones de ese prefijo forman parte de las 48 clases agrupadas en la hoja compartida.

En H=164 la firma 4232 aparece primero en 4912 clases a fecha 72 y en otras 144 a fecha 91. En 48 de las primeras, antes de que basten cuatro pasos, aparece también 4070 en la fecha 91. Su visita con cuatro llega en 112. Por ello los exclusivos pasan de 4912 a 5008 al mover el corte de 90 a 91. La diferencia de 96 oculta dos movimientos opuestos.

Como contraste, en H=256 la primera firma 4232 se observa en 72, 91, 156 y 175. En K=195 añadirla cubre 1021568 clases más. Las dos reglas necesitan 175 cifras binarias para decidir sobre esta población. En 196 las dos decisiones son constantes.

## De ocho cifras ternarias a cuatro

Las ocho cifras distinguen las dos firmas. Para responder si hay una visita nueva del quinto paso basta comprobar xᵢ≡20 módulo 81 con 500xᵢ≤1013n. La necesidad en la primera fecha se obtuvo arriba. La suficiencia es la identidad de cinco pasos. El [teorema cuatroCifras](CifrasQuinto.lean) vale para cualquier K bajo la condición de que cuatro pasos aún no alcancen.

### Borde en la fecha 26

| Origen | Resto de x₂₆ módulo 81 | ¿Hay visita de cinco hasta 26? |
|---:|---:|---|
|102839577375057613550545968978939|20|Sí|
|119107362825679008354235307678715|74|No|

Ambos orígenes tienen primera fusión en H=107. No hubo visita de hasta cinco pasos hasta la fecha 25 ni de hasta cuatro hasta 26. En 26 ambos tienen p=q=17, y=x+6, ⌊500x/n⌋=962 y x≡20 módulo 27. Así, **tres cifras del sitio actual no bastan**, incluso con esos datos adicionales. La conclusión se refiere a esa información local. No se impone un límite a otros algoritmos que lean el historial o el cociente sin redondear. [Los testigos](CifrasQuinto.lean) se verifican mediante evaluación entera, el marco completo y el descarte inverso de las fechas 22 a 26.

### A/B/C/D al suprimir una cifra

En `abc_quinto_cifras` se compara el aviso correcto con el que sustituye 81 por 27. Los dos incluyen las visitas de cuatro pasos o menos. La condición inicial es K=22. Aquí C y D cuentan **avisos**, incluidos los erróneos. D−B mide falsos positivos hasta K. Quedan N−D sin aviso y N−B sin visita. Esta separación evita confundir un descarte de trabajo con una demostración de visita.

| H | K | N | A | B | C | D | D−B | Sin aviso | Sin visita |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|107|23|6077|0|0|0|75|75|6002|6077|
|107|26|6077|0|75|0|150|75|5927|6002|
|107|28|6077|0|5919|0|5994|75|83|158|
|107|42|6077|0|5921|0|5997|76|80|156|
|107|45|6077|0|5923|0|5998|75|79|154|
|107|47|6077|0|6069|0|6072|3|5|8|
|107|66|6077|0|6077|0|6077|0|0|0|
|126|23|481280|0|0|0|6383|6383|474897|481280|
|126|26|481280|0|6383|0|12766|6383|468514|474897|
|126|28|481280|0|467762|0|474145|6383|7135|13518|
|126|42|481280|0|467950|0|474427|6477|6853|13330|
|126|45|481280|0|468138|0|474521|6383|6759|13142|
|126|47|481280|0|480512|0|480802|290|478|768|
|126|66|481280|0|481256|0|481275|19|5|24|

En H=107 los 75 avisos de la fecha 23 y las 75 primeras visitas de la fecha 26 pertenecen a grupos disjuntos. De los primeros se confirma una visita en 45, 72 en 47 y dos en 66. En H=126 la fecha 26 tiene 6383 visitas frente a 12766 avisos. En 66 quedan 24 clases sin visita, de las cuales sólo cinco están sin aviso. Las dos reglas requieren 64 cifras binarias en este último corte. Ahorrar una cifra ternaria no ahorra aquí ninguna binaria.

## Reproducción y límites

El [cálculo de firmas](control_firma_quinto.py) lee `fase3ramas` hasta H=164 y `fase3arbol` para las seis poblaciones posteriores en [afirmaciones.db](../../afirmaciones.db). Cada camino termina al primer éxito con cuatro pasos. Se conservan también la primera fecha parcial y la completa. Al compartir subárboles se cuentan por separado los caminos de entrada y sus sufijos. El [lote de firmas](firmas_20261214.jsonl) contiene 21403 nodos en `fase3firmas`. Las tres series producen 600 puntos y 564 cruces. La [salida](evidencia_firma_quinto.txt) conserva los dos pasos del cuadro inicial y las incidencias por fecha.

Con p impares izquierdos hasta i, la razón xᵢ/n está entre S=3ᵖ/2ⁱ y S·(1+1/(3n))ⁱ por el suelo. Para cada i de 22 a 256 se comprueba el mayor S≤1013/500 en el extremo n=1989627. Su cota superior sigue dentro del corte. Así, en ese intervalo finito la pendiente basta para decidir la altura. El otro cálculo extiende físicamente ambos representantes, enumera las paridades de la visitante y compara en enteros. Se coteja el histograma conjunto de las tres fechas en las doce poblaciones.

El [control de cifras](control_cifras_quinto.py) parte de las [5398 proyecciones de 66 cifras](cinco_20261214.jsonl). La columna `aviso` en `fase3prefijos` contiene la primera fecha del filtro de tres cifras unido a cuatro pasos. El valor 67 significa que hasta 66 no hubo aviso. La [evidencia](evidencia_cifras_quinto.txt) incluye los dos orígenes completos de la prueba. Son 76 puntos y 72 cruces adicionales sobre cuatro poblaciones.

Desde esta carpeta, con la base ya generada, se pueden repetir los cálculos.

```bash
python3 -B control_firma_quinto.py --base ../../afirmaciones.db --hasta 256 --salida /tmp/firmas.jsonl
cmp /tmp/firmas.jsonl firmas_20261214.jsonl
python3 -B control_cifras_quinto.py --base ../../afirmaciones.db
python3 -B consultar.py --abcd --serie abc_quinto_4232 --indice 164
python3 -B consultar.py --serie abc_quinto_4232 --indice 145 --plazo 71 --detalle --resto 43186996465489271683177467
python3 -B consultar.py --abcd --serie abc_quinto_cifras --indice 126
python3 -B verificar_variaciones.py --solo-base
```

Tras [Levantamientos](Levantamientos.lean), compilar FirmaQuinto, RestoQuinto, AdelantoQuinto y CifrasQuinto. Lean 4.32.2 verifica las filas y los ejemplos por el núcleo. Los `#print axioms` del conjunto usan a lo sumo propext, Classical.choice y Quot.sound. Los conteos por clase y la búsqueda de los primeros cortes de discrepancia se comprueban en Python.
