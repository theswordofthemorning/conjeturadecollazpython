# Gatas y Ratón · Desde qué levantamiento sirve una visitante

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Del sitio físico al prefijo](ESCALA_PREFIJO.md) · [Lean](Levantamientos.lean) · [SQLite](VARIACIONES.md)

**Sin cota sobre la fecha i, una visita física de hasta cinco pasos se prolonga por la misma rama inversa para todo t≥⌈i/30⌉.** Por debajo de ese corte se obtiene una fórmula exacta para decidir desde qué t aparece la visita. Cubrir el prefijo completo exige que el inicio sea cero. Para presupuestos de hasta quince se usa la reducción de primeras visitas.

## Enunciado

En los enteros positivos se itera T(x)=x/2 en pares y (3x+1)/2 en impares, también tras 1. Sean xᵢ=Tⁱn e yᵢ=Tⁱ(n+1), con pesos pᵢ,qᵢ de impares en [0,i). Se supone xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n para 0≤i≤H, con x_H=y_H y p_H=q_H. Se admite una fusión equilibrada posterior a la primera.

Sean i≤H, j≤min(i,5) y 0<u<n con Tʲu=xᵢ. Fijamos B=2ⁱ, r=n mod B, tₙ=⌊n/B⌋, p=pᵢ, a el peso de u en j pasos y b=2ʲ·3^(p−a). Entonces existen enteros m>0 y b>0 que cumplen

    u=m+b tₙ,     b+5·2ʲ≤B,     3m<3r+i,
    Tʲ(m+bt)=Tⁱ(r+Bt)     para todo entero t≥0.

Esta identidad vale incluso si r+Bt sale del marco. La rama da una visitante menor exactamente desde el siguiente umbral L.

    L=0                         si m<r,
    L=1+⌊(m−r)/(B−b)⌋           si m≥r.

Así L≤tₙ. Además L≤⌈i/(15·2ʲ)⌉≤⌈i/30⌉. La cota final es suficiente. Su optimalidad queda abierta.

[Franjas.Escala.ramaCorta](Levantamientos.lean) construye la rama para cada visita de hasta cinco pasos. [exacto e inicioClaro](Levantamientos.lean) certifican el umbral y la cota uniforme. Para J≤15 y K≤H, [levantamientos](Levantamientos.lean) caracteriza la existencia de visita física hasta K con j≤i por una de estas ramas con j≤min(i,J,5) y L≤tₙ. En efecto, [primerasVisitas](PrimerasVisitas.lean) reduce el presupuesto conservando la primera fecha. Para visitas de seis a quince pasos se obtiene una rama corta suficiente, sin exigir que reproduzca la misma visitante larga.

El [resultado anterior](ESCALA_PREFIJO.md) asegura la existencia de un certificado con L=0 hasta K=1617916032. Aquí K es arbitrario, pero se permite L positivo. Si n<2ⁱ en la primera visita, tₙ=0 fuerza L=0 sin límite en i.

## Demostración

En una visita de esta clase i≥22, j≥1 y n≡1989627 módulo 2²¹ por [las primeras fechas](PRIMERAS_VISITAS.md#por-qué-basta-mirar-una-rama) y el [prefijo forzado](PrefijoVecinas.lean). En particular p≥14. Escribimos X=Tⁱr, A=3ᵖ, D=3ᵃ, W=2ʲ. La [inversión](TransferenciaEscala.lean) sobre el representante r es posible porque X≥r≥1989627 y a≤p. Al conservar el cociente original se obtiene u=m+b tₙ para m>0 y Db=WA. La paridad de los primeros j pasos de m queda fija al sumar múltiplos de W. Por ello se tiene Tʲ(m+bt)=X+At para todo t natural.

### La pendiente de la visitante

Para el lado izquierdo se cumple A(n+1)≤Bxᵢ. En 21 se verifica con el resto 1989627, el sitio 4537745 y el peso 14. La pendiente al añadir múltiplos de 2²¹ es idéntica en ambos miembros. Después, cada paso conserva la desigualdad porque el término aditivo es no negativo.

Para la visitante se cumple Wxᵢ<D(n+1). En efecto, la cota [visitante](CostoEscala.lean) da Wxᵢ≤D(u+W). Si D<W, como W≤32 y xᵢ≥n, se deduciría n<32². Para D≥W se escribe u=w+Wv, con 0≤w<W. El núcleo de Lean comprueba W Tʲw<D(w+2) para j≤5 y w<32 cuando D=3^peso(j,w)≥W. Por tanto Wxᵢ<D(u+2)≤D(n+1).

Multiplicar la cota izquierda por W y usar Db=WA da b<B. Además B−b=W(2^(i−j)−3^(p−a)). El entero positivo entre paréntesis es 5 o 7 módulo 8, pues i−j≥3 y cada potencia de tres es 1 o 3 módulo 8. Así B−b≥5W≥10.

### El coste en el resto mínimo

Como Dm≤WX, se tiene Am≤Xb. Multiplicar por tₙ y sumar Xm da xᵢm≤Xu. Por [cociente81](UnaLongitud.lean), el suelo y las paridades comunes de r y n implican 3nX≤(3r+i)xᵢ. Al combinar se obtiene

    3n xᵢ m ≤ 3n X u ≤ (3r+i) xᵢ u < (3r+i) xᵢ n.

Se cancelan los factores positivos. Para garantizar m+bt<r+Bt basta entonces i≤3(B−b)t. Usando sólo que b y B son pares y distintos bastaba i≤6t. Con el cálculo módulo ocho basta i≤30t. Para decidir sin pérdida se despeja la desigualdad estricta en t. Cuando m=r se debe empezar en uno, de ahí el uno adicional en la fórmula de L.

## Fase 3 al cambiar el levantamiento

Se seleccionan en [afirmaciones.db](../../afirmaciones.db) las clases de primera fusión equilibrada H de `fase3ramas` cuya primera visita de un paso llega en i=H−4. En las poblaciones registradas hasta 164 esto sucede sólo en H=145 y 164. Cada prefijo seleccionado tiene una única continuación de cuatro cifras. Se toma un voto por clase de primera fusión, con representante mínimo N módulo 2ᴴ.

Se comparan los mismos orígenes al pasar de N a N+s·2ᴴ con s=1 y 2. El plazo en SQLite es s. El índice de la rama es t=⌊N/2ⁱ⌋+16s. Las tres series comparan reglas consecutivas de esta lista.

1. **Paridad** usa i≤6t.
2. **Módulo 8** usa i≤30t.
3. **Salto** usa i≤3(B−b)t.
4. **Umbral** usa directamente m+bt<r+Bt.

A y B cuentan las clases decididas por la primera regla del par en s=0 y en el s indicado. C y D son las uniones en esos dos cortes. Las reglas son crecientes en fuerza, así que la segunda cubre la unión. Las preguntas restantes indican dónde se necesita un criterio más fino. Se escogieron clases que ya tienen visita física.

| Par | H | s | N.º de clases | A | B | C | D | Quedan en 0 | Quedan en s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Paridad / Módulo 8|145|1|204|0|107|142|204|62|0|
|Paridad / Módulo 8|145|2|204|0|204|142|204|62|0|
|Paridad / Módulo 8|164|1|6018|0|1863|3713|6018|2305|0|
|Paridad / Módulo 8|164|2|6018|0|6018|3713|6018|2305|0|
|Módulo 8 / Salto|145|1|204|142|204|195|204|9|0|
|Módulo 8 / Salto|145|2|204|142|204|195|204|9|0|
|Módulo 8 / Salto|164|1|6018|3713|6018|5650|6018|368|0|
|Módulo 8 / Salto|164|2|6018|3713|6018|5650|6018|368|0|
|Salto / Umbral|145|1|204|195|204|204|204|0|0|
|Salto / Umbral|145|2|204|195|204|204|204|0|0|
|Salto / Umbral|164|1|6018|5650|6018|6018|6018|0|0|
|Salto / Umbral|164|2|6018|5650|6018|6018|6018|0|0|

En H=164 la paridad por sí sola no decide ningún representante mínimo. Módulo 8 se deciden 3713. Usar el salto real resuelve otros 1937 sin aumentar las 140 cifras binarias necesarias para distinguir las decisiones en esta población. Los 368 que aún faltan tienen t=0. La fórmula exacta da L=0 en todas las clases. Al sumar 2¹⁶⁴ ya basta el criterio módulo 8 para todas. En H=145 se pasa de 62 sin decidir a nueve y después a cero.

## Contraste y reproducción

El [control](control_elevaciones.py) lee las 6222 ramas de [afirmaciones.db](../../afirmaciones.db). En cada resto r reconstruye X y A. Busca el único t de 0 a 15 que da las paridades izquierdas 1,1,0,1 en X+At, forzadas por [la marca final](PLAZOS_FUSION.md#la-visita-de-un-paso). De ahí N=r+Bt. El cálculo de la visitante usa m=(2X−1)/3 y b=2A/3.

La segunda comprobación itera ambos sitios físicos desde N+s·2ᴴ y su vecino para cada s. Comprueba suelo, techo, pesos, primera fusión y primera fecha con inversa impar menor. La inversa par es al menos 2n. Se compara el origen encontrado con m+b(t+16s), usando t para las cuatro cifras de N. También se comprueban los 32 restos del coste corto a cada profundidad de cero a cinco. El [lote](elevaciones_20261214.jsonl) guarda N y los cuatro primeros valores de s que bastan. La [salida](evidencia_elevaciones.txt) conserva las frecuencias de las cifras altas y de los umbrales.

Desde esta carpeta se puede contrastar el lote y buscar uno de los 368 casos en que falta aplicar el umbral. El filtro `--resto` del lector muestra sólo las preguntas que quedan abiertas.

```bash
python3 -B control_elevaciones.py --base ../../afirmaciones.db --indices 145 164 --salida /tmp/elevaciones.jsonl
cmp /tmp/elevaciones.jsonl elevaciones_20261214.jsonl
python3 -B consultar.py --abcd --serie abc_elevacion --indice 164
python3 -B consultar.py --serie abc_salto --indice 164 --plazo 0 --detalle --resto 2963895779110230349464439208408472181056363515
python3 -B verificar_variaciones.py --solo-base
```

Tras las [dependencias anteriores](ESCALA_PREFIJO.md#lectura-y-reproducción), compilar TransferenciaEscala y Levantamientos en ese orden. Lean 4.32.2 certifica el enunciado general. El control de residuos cortos no usa axiomas y los demás `#print axioms` indican a lo sumo propext, Classical.choice y Quot.sound. Las tablas son conteos exactos en Python sobre las clases indicadas.

El [adelanto exclusivo del quinto paso](ADELANTO_QUINTO.md) siempre tiene una rama con L=0. También hay L=0 si [cuatro adelanta a uno](ADELANTO_CUATRO.md). La [cota de tamaño](TAMANO_VISITANTE.md) completa L=0 en la primera fecha para cualquier presupuesto de cuatro a quince. Queda por decidir si la primera visita de un paso puede exigir L>0. Para que una rama lo exija hacen falta simultáneamente m≥r y tₙ≥1. En particular n≥2ⁱ+r. La cota uniforme y las mediciones aquí descritas no excluyen ese caso en general.
