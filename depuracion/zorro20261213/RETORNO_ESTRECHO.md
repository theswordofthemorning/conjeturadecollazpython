# Gatas y Ratón · Volver a una franja estrecha

**14 de diciembre de 2026.** En el marco de fusión equilibrada la visita física y la fórmula afín son equivalentes para **0≤J≤15 y K≤min(H,2^65536)**. No se impone cota a H. El alcance anterior era [2^4096](CUPO_RESTO.md). Se obtiene una segunda exclusión sin límite de fecha. Si la primera visita de uno en i carece de certificado hasta i, necesariamente

    i > 2^65536,       r = n mod 2ⁱ > 2^275994.

La prueba combina deducciones escritas y dos cálculos finitos con enteros. La [parte formalizada](#verificación) conserva hipótesis explícitas. La equivalencia para todo K sigue abierta.

## Pregunta en un origen fijo

T divide los pares por dos y lleva cada impar a (3x+1)/2, continuando tras 1. Para n entero positivo se escriben xⱼ=Tʲn, yⱼ=Tʲ(n+1) y pⱼ,qⱼ para los pesos de entradas impares en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H, con x_H=y_H y p_H=q_H. J,K,H se miden en pasos y 0≤K≤H.

* V(J,K) pide Tᵈu=xⱼ para 0<u<n, j≤K y 0≤d≤min(j,J).
* F(J,K) pide, con los mismos límites de j,d y R=n mod 2ʲ, enteros 0<m<R, 0<b≤2ʲ con Tᵈ(m+bt)=Tʲ(R+2ʲt) para todo entero t≥0. Sólo se exige el marco en n.

Por [Cuarta.bastaUno](ADELANTO_CUATRO.md) basta V(1,K) ⇒ F(1,K). Si se da la visita, sean i la primera fecha de uno y h la primera fecha con a lo sumo cuatro pasos, así que h≤i. Suponer que falta F(1,i) es suficiente para investigar un fallo. Por [el cupo del resto](CUPO_RESTO.md#qué-exigiría-un-fallo-posterior), con L mínimo tal que r≤1024·2ᴸ, se tiene

    i>2^4096,   n≥2ⁱ,   L≥512,   512·2ᴸ<r,   Xⱼ=Tʲr≥r para j≤i.

Los primeros i bits de paridad de n y r coinciden. Además Xⱼ≡xⱼ mod 81 desde j=21 hasta i. Se usa q para un exponente binario, distinto del peso qⱼ. Se reutilizan las [dos comparaciones](CUPO_RESTO.md#dos-maneras-de-obtener-la-misma-desigualdad) que dan enteros 1≤q≤i, a≥0 con

    3ᵃ<2ᑫ,   9r≤2(q+1)(G+1) para todo entero G>0 con (G+1)3ᵃ≤G·2ᑫ.      (1)

Siempre sirven q=i−1, a=pᵢ−1. También sirve q=k−j si Xⱼ=Xₖ con 21≤j<k≤i, tomando a igual al peso de la vuelta en el representante r. La repetición no se exige en n.

## Elegir las fechas

En 21≤j<i la pendiente Wⱼ=3^(pⱼ)/2ʲ supera 0,999999 y es menor que 17/2. Si xⱼ≡2 mod 3 supera 1,5·0,999999. Si qⱼ=pⱼ+1 es menor que 17/6. Son los [filtros del cupo](CUPO_RESTO.md#cómo-limitar-q-sin-conocer-i).

Con m=22000 elegir j=21+u y un peso auxiliar 14+v tales que

    1 ≤ w=3ᵛ/2ᵘ < 1+1/m,     s=(3¹⁴/2²¹)w.

Se empieza en u=v=0. Sólo caben Wⱼ=s o 3s, porque s/3 queda bajo el piso y 9s supera el techo. El bit que indica el triple determina ⌊16Wⱼ⌋, respectivamente 36 o 109. Para volver a la franja sirven dos parejas distintas de incrementos de (u,v).

| Uso | Bajar | Subir | Máximo de pasos |
|---|---|---|---:|
| Elegir los comienzos | (24727,15601) | (25781,16266) | 25781 |
| Partir una ventana | (125743,79335) | (126797,80000) | 126797 |

Si ℓ y U son los factores 3^(Δv)/2^(Δu) de una fila, ℓ<1<U y U/ℓ=3^665/2^1054<1+1/m. Se baja cuando wℓ≥1. En otro caso 1<wU<U/ℓ. La primera fila permite muchos comienzos y la segunda deja suficiente margen para pagar la elección entre dos cortes.

## Contar las ventanas

Un código guarda el bit anterior, la terna inicial (z,c,t) y la palabra de L paridades izquierdas. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ si z=0, o c=3^(z−1)yⱼ−xⱼ si z≥1. Se incluyen en los filtros ambos extremos j y j+L.

* Para J=1, antes de i se usan las 190 ternas de [UnaDatos](UnaDatos.lean).
* Para J=4, antes de h bastan las 102 de [MarcaCuatroDatos](MarcaCuatroDatos.lean). [Simultanea.sinCuatro](Simultanea.lean) vale aunque h<i.

Sea P_J(L) el número de códigos distintos posibles en una ventana entera anterior a la visita indicada, con **cualquier** comienzo en la franja. En adelante el subíndice del cupo es J. Se calcula una cota superior C_J(d) para d≤126797. Tras k pasos sea e el bit inicial más el peso del prefijo. Con A=3¹⁴m, B=3¹⁴(m+1), C=2²¹m se exige que

    [A·3ᵉ/(C·2ᵏ), B·3ᵉ/(C·2ᵏ))

interseque el intervalo permitido por la terna actual. Se admite una fase distinta en cada prefijo, lo que sólo puede aumentar el recuento. El menor e con extremo superior sobre 0,999999 tiene extremo inferior mayor que 17/18. El programa comprueba esto en cada k. Sólo queda como segunda opción e+1. Para la opción baja con z=0 y para admitir la alta se exige 6A·3ᵉ<17C·2ᵏ. La alta exige también z>0. En la baja se comprueba el piso adicional si t≡2 mod 3.

Se comienza con una unidad por terna y bit. Para cada bit izquierdo a se actualiza la terna con bit derecho (a+c) mod 2 y resto 41(3ᵃt+a) mod 81, usando [las transiciones](control_franjas.py). Se añade a al exponente, se acumulan multiplicidades por destino y se toma el total tras filtrar cada longitud. Los [enteros calculados](evidencia_retorno_estrecho.txt) dan lo siguiente. El margen en g es ⌊R·g/100000⌋ menos el número de cifras binarias de C_J(g).

| J | R | Máximo D de cifras menos ⌊R·d/100000⌋ | Primera d del máximo | Cifras y margen en 125743 | Cifras y margen en 126797 |
|---|---:|---:|---:|---:|---:|
| 1 | 23735 | 16 | 2915 | 29831 y 14 | 30082 y 13 |
| 4 | 10485 | 20 | 3480 | 13181 y 3 | 13292 y 2 |

En consecuencia P_J(d)≤2^(⌊R·d/100000⌋+D) hasta 126797 y para cada uno de los dos cortes g se tiene 2P_J(g)≤2^⌊R·g/100000⌋.

Para d mayor se toma una realización por código. Con la segunda fila de saltos se vuelve a la franja en g=125743 o 126797. El sufijo vuelve a ser una ventana con comienzo en la franja. Se recupera el código inicial concatenando las paridades y conservando la terna y el bit iniciales. Por tanto

    P_J(d) ≤ P_J(125743) P_J(d−125743) + P_J(126797) P_J(d−126797).

Por inducción cada sumando ocupa a lo sumo la mitad de la cota, pues la suma de los pisos no supera el piso de la suma. Así la cota para P_J vale a toda longitud. Este paso usa realizaciones de los códigos. No se prolonga la relajación C_J por esa recurrencia.

En [el margen de los dos cortes](MARGEN_CORTES.md) se conservan las 14 y 13 cifras sobrantes de la primera fila. Con dos rondas se eleva el requisito de L a 276095 y se exige el exponente 190657/59343 en todo fallo. Se conservan a continuación las deducciones con la cota de partida.

## Separación de potencias

Sea Q=2^65536. Para 1≤q≤Q y 3ᵃ<2ᑫ se comprueba

    λ=q log 2−a log 3 > 1/(2²⁶ q).                                        (2)

Los logaritmos son naturales. Ninguno de los dos métodos forma 2^Q.

**Vecinos dirigidos.** Para θ=log 2/log 3 empezar en 0/1 y 1/1. Los errores positivos son d log 2−p log 3 para el vecino inferior p/d y c log 3−b log 2 para el superior c/b. Sus intervalos [l,h] y [x,y] se expresan en unidades de 1/M, M=2^131136. Inicialmente se encierran log 2 y log(3/2) con [log_mas_uno](control_cupo_resto.py). Para log(1+1/m) se suman 2/((2k+1)(2m+1)^(2k+1)), k≥0, redondeando cada término hacia abajo. Al primer numerador escalado 2M/(2m+1)^(2k+1)<1, la cola cuesta menos de dos unidades por suma geométrica. Se añade además una unidad por redondeo.

Si d+b≤Q y l>y se toman n=min(⌊(l−1)/y⌋,⌊(Q−d)/b⌋) mediantes inferiores. Se cambia (l,h,d) por (l−ny,h−nx,d+nb). Si x>h se hace lo simétrico. Se comprueba que siempre hay signo decidido y que d·l≥M/2¹⁷ por el número de cifras de los dos factores. Basta verificar los extremos de cada lote por concavidad de (d+jb)(l−jy). Son 38473 lotes y 551411 mediantes.

Para un q dado se considera el primer par con d+b>q, incluyendo los pasos interiores de los lotes. Ambos denominadores son ≤q y el determinante vale uno. Toda fracción estrictamente intermedia tiene denominador al menos d+b por descomposición en los dos vecinos con coeficientes enteros positivos. Así a/q≤p/d y λ≥(q/d)l/M≥1/(2¹⁷q), suficiente para (2).

**Control independiente.** [La serie alternada](verificar_cupo_resto.py) de log(1+1/m), con m=2,3 y unidad 2^131184, da a₀,b₀ para log(3/2), log(4/3), con error a lo sumo una unidad por término y otra por el resto. Escribiendo A=a₀+b₀, B=2a₀+b₀ y e,f para los dos errores máximos en unidades enteras, se verifica (3e+2f)·2^131136<B. Al usar 0<θ<1 y restar θB de A resulta |A/B−θ|<2^(−131136).

Euclides para A/B llega al primer denominador mayor que 4Q en 38474 cocientes, el mayor 59599<2²⁰. Para cualquier q≤Q tomar el primer convergente p/s con s>4q. Por la recurrencia de denominadores s<2²³q. Los convergentes consecutivos tienen determinante absoluto uno por la misma recurrencia y encierran A/B por los restos alternantes. Luego |sA/B−p|<1/s, también si es exacto. Por ello q|sθ−p|<1/4+2^(23−64)<1/2. Como p/s es irreducible y s>q, |pq−as|≥1. Se sigue |qθ−a|>1/(2s). Multiplicar por log 3>1/2 da (2).

## Consecuencia para la transferencia

Poner N=P_J(L), K_J=25781N+L+22. El coste de elegir las fechas queda absorbido en

    K_J ≤ 2^S_J,   S₁=⌊23735L/100000⌋+32,   S₄=⌊10485L/100000⌋+36.

En efecto L+22≤2^(⌊R·L/100000⌋+D) pues R≥10000 y D≥16, y 25782≤2¹⁶. Para L≥512 ambos S_J son ≤⌊L/3⌋.

Si i≥K₁, las N+1 fechas de la primera fila de saltos, incluida 21, acaban su ventana estrictamente antes de i. Cada comienzo es ≤21+25781N≤r/256. Al repetirse el código, las pendientes están en la misma franja de ancho 1/16, los X coinciden módulo 81 y las paridades dan igualdad módulo 2ᴸ. [La recuperación del sitio](CUPO_RESTO.md#por-qué-el-código-distingue-el-sitio) da una distancia menor que 81·2ᴸ, así que Xⱼ=Xₖ. Resulta (1) con q+1≤K₁. Si i<K₁ vale la misma cota usando q=i−1.

Si q≤Q, por (2) y exp(λ)≥1+λ sirve G=2²⁶q en (1). Pero

    2(q+1)(G+1) ≤ 2²⁷(q+1)² ≤ 2^(27+2⌊L/3⌋) ≤ 2ᴸ < 9r.

Luego i≥q>Q. Además S₁≤65536 hasta L=275984 inclusive. Por tanto L≥275985 y r>2^275994. La cota es una condición necesaria. El primer L que queda fuera no aporta un contraejemplo.

### Cuánto se tendrían que acercar las potencias

Desde L=275985 se tiene S₁≤19L/80 y S₄≤21L/200. En el caso general (q+1)^80≤2^(19L). Si además h≥i^β con 0≤β≤1, se puede usar la segunda población. Para h≥K₄ hay repetición antes de h, luego (q+1)^β≤q+1≤K₄. En otro caso sirve q=i−1 y (q+1)^β≤h<K₄. Se escoge la más fuerte de las dos deducciones, que podrían usar q distintos. Resulta

    (q+1)^(1+α) ≤ 2ᴸ,     α=max(61/19, 200β/21−1).

Como 1+α≥80/19, se tiene q+1≤2^⌊L/3⌋ y la misma exclusión da q>Q. Tomando G=⌈1/λ⌉ en (1) se obtiene 2+1/λ≥9r/(2(q+1))>2304(q+1)^α. Por tanto se requiere

    0 < q log 2−a log 3 < 1/(2048·(q+1)^α),     2^65536<q≤i.

| Supuesto sobre el primer h | α que se puede exigir |
|---|---:|
| Cualquiera | 61/19 |
| h²⁰≥i¹¹ | 89/21 |
| h^800≥i^441 | 17/4 |
| h=i | 179/21 |

En [la comparación anterior](FECHAS_JUNTAS.md#aplicación-a-la-transferencia) se exigía h²⁵≥i²¹ para 17/4. Incluso una cota inferior λ≥1/(32·q^4,235) para todos los pares restantes bastaría para descartar h²⁰≥i¹¹, pues 89/21>4,235. Esa cota inferior queda como hipótesis. Sigue pendiente excluir las aproximaciones necesarias para un fallo a fecha libre.

La [frecuencia de cuatro](FRECUENCIA_CUATRO.md#qué-se-exige-a-un-fallo) permite exigir una aproximación más estrecha aunque h sea temprana, usando cualquier tramo anterior a i con la longitud y la frecuencia indicadas.

## Tablas A/B/C/D de Fase 3

Se conservan todos los cruces del [lote](retorno_estrecho_20261214.jsonl) en [fase3variaciones](VARIACIONES.md) y su vista `fase3abcd`. A y B miden la primera regla al inicio y en el corte. C y D miden la unión de las dos reglas en esos mismos puntos. Las dos últimas columnas son N−C y N−D. Cada fila mantiene la misma población del corte inicial de la serie. Los votos evalúan presupuestos suficientes y sus cambios. No miden la frecuencia de orígenes que fallan.

### Malla antes de uno

En `abc_malla_uno` hay un voto por L=4096,…,8191. El índice τ=2420 expresa la tasa por 10000 y el corte es m, partiendo de 256. Para cada m se vuelve a contar con anchura relativa 1/m. La primera regla pide

    126797·C₁(L)+L+22 ≤ 2^⌊τL/10000⌋.

La segunda sustituye 126797 por el mínimo salto máximo que permite dos traslados con ℓ<1<U y U/ℓ<1+1/m. Se recorre la longitud creciente guardando la menor subida y la mayor bajada disponibles. Para cada longitud bastan las dos potencias de tres que encierran la potencia de dos. Las tasas de ambas series de mallas son exploratorias, elegidas para observar los cambios.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2420|384|4096|0|0|0|1484|4096|2612|
|2420|512|4096|0|5|0|1724|4096|2372|
|2420|768|4096|0|581|0|2174|4096|1922|
|2420|1024|4096|0|931|0|2059|4096|2037|
|2420|1536|4096|0|1555|0|2411|4096|1685|
|2420|2048|4096|0|1555|0|2281|4096|1815|
|2420|3072|4096|0|1555|0|2191|4096|1905|
|2420|4096|4096|0|1555|0|2139|4096|1957|
|2420|8192|4096|0|1555|0|2082|4096|2014|
|2420|12000|4096|0|1555|0|2066|4096|2030|
|2420|16000|4096|0|1555|0|2066|4096|2030|
|2420|22000|4096|0|1555|0|2054|4096|2042|

De 768 a 1024 la primera regla gana 350 longitudes. La unión pierde 115 sin que entre ninguna. El salto máximo pasa de 1054 a 3647. Para estas longitudes la mejor unión observada es la de 1536. La elección de 22000 para la inducción usa los márgenes en 125743 y 126797.

### Malla antes de cuatro

En `abc_malla_cuatro` se repite la comparación con τ=1100 y C₄. También aquí el mejor corte de los trece medidos es 1536. De 1536 a 22000 las coberturas de la primera regla permanecen iguales y la unión pierde 243 longitudes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1100|384|4096|0|0|0|0|4096|4096|
|1100|512|4096|0|0|0|145|4096|3951|
|1100|768|4096|0|0|0|1355|4096|2741|
|1100|1024|4096|0|366|0|1474|4096|2622|
|1100|1536|4096|0|1470|0|2200|4096|1896|
|1100|2048|4096|0|1470|0|2043|4096|2053|
|1100|3072|4096|0|1470|0|1991|4096|2105|
|1100|4096|4096|0|1470|0|1981|4096|2115|
|1100|8192|4096|0|1470|0|1964|4096|2132|
|1100|12000|4096|0|1470|0|1961|4096|2135|
|1100|16000|4096|0|1470|0|1961|4096|2135|
|1100|22000|4096|0|1470|0|1957|4096|2139|

La comparación por longitud en `afirmaciones.db` permite comprobar si alternar entre las trece mallas cubre alguna pregunta adicional. Agrupar primero por `resto`, que en estas dos series guarda L, evita contar dos veces las longitudes compartidas. En ambas series la unión coincide con el conjunto cubierto en 1536. Este control sólo compara los cortes medidos.

```sql
WITH por_longitud AS (
    SELECT serie, resto,
           max(formula) AS alguna_formula,
           max(copa) AS alguna_ampliada,
           max(CASE WHEN plazo=1536 THEN max(formula,copa) ELSE 0 END) AS en_1536
    FROM fase3clases
    WHERE serie IN ('abc_malla_uno','abc_malla_cuatro')
    GROUP BY serie, resto
)
SELECT serie, count(*) AS preguntas, sum(alguna_formula) AS formula,
       sum(max(alguna_formula,alguna_ampliada)) AS union_mallas,
       sum(en_1536) AS con_1536,
       sum(1-en_1536) AS pendientes
FROM por_longitud
GROUP BY serie
```

### Alcance de la separación

En `abc_alcance_retorno` el índice es 65536 y el corte t limita q a 2ᵗ para el cálculo de separación. Desde t=4096 se comparan 9L≤32t y S₁≤t, un voto por L entre 512 y 276000 de 128 en 128, añadiendo el último admitido y el primero excluido por cada regla y corte, sin repetir. En el corte final se pasa del límite 233016 al 275984. Sólo queda 275985 en esta rejilla.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|65536|8192|2189|111|229|133|272|2056|1917|
|65536|16384|2189|111|461|133|546|2056|1643|
|65536|32768|2189|111|920|133|1089|2056|1100|
|65536|49152|2189|111|1379|133|1632|2056|557|
|65536|61440|2189|111|1724|133|2047|2056|142|
|65536|65000|2189|111|1825|133|2166|2056|23|
|65536|65535|2189|111|1842|133|2186|2056|3|
|65536|65536|2189|111|1844|133|2188|2056|1|

### Exigencia de la brecha

En `abc_brecha_retorno` se da un voto a cada b de 0 a 1000 con β=b/1000 en la hipótesis h≥i^β. Se pide alcanzar α≥(8500−t)/1000, partiendo de t=0. Se comparan max(23/9,25β/4−1) y max(61/19,200β/21−1). En t=4262 la segunda alcanza 4,238 desde b=550. Quedan 550 hipótesis sin esa garantía. Para 3,210 se cubren las 1001.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|8500|500|1001|0|0|3|56|998|945|
|8500|2000|1001|0|0|3|213|998|788|
|8500|3250|1001|0|1|3|344|998|657|
|8500|3500|1001|0|41|3|371|998|630|
|8500|4250|1001|0|161|3|449|998|552|
|8500|4261|1001|0|162|3|450|998|551|
|8500|4262|1001|0|162|3|451|998|550|
|8500|4500|1001|0|201|3|476|998|525|
|8500|5000|1001|0|281|3|528|998|473|
|8500|5289|1001|0|327|3|558|998|443|
|8500|5290|1001|0|327|3|1001|998|0|
|8500|5500|1001|0|361|3|1001|998|0|
|8500|5944|1001|0|432|3|1001|998|0|
|8500|5945|1001|0|1001|3|1001|998|0|

## Verificación

* [Control](control_retorno_estrecho.py) contrasta primero 16384 votos de `abc_exponente_ventana` en `afirmaciones.db` con los cupos anteriores. Escribe el lote con `--salida` y deja las cuentas en [la evidencia](evidencia_retorno_estrecho.txt).
* [Segundo cálculo](verificar_retorno_estrecho.py) usa predecesores construidos con representantes enteros, tres exponentes candidatos y divisiones racionales para buscar los retornos. Repite las desigualdades de los cupos y compara 26 huellas SHA-256 para 450204 enteros. Cada total lleva dos bytes de longitud en bits y luego sus bytes mínimos, de mayor a menor peso. Se contrastan los 141212 votos contra el lote con `--lote` o contra la base sin esa opción.
* [RetornoEstrecho](RetornoEstrecho.lean) prueba los saltos y las franjas. [BrechaEstrecha](BrechaEstrecha.lean) extrae la repetición bajo la premisa de codificación. [CotasRetorno](CotasRetorno.lean) da la inducción abstracta, el coste y los redondeos. [UmbralRetorno](UmbralRetorno.lean) demuestra las condiciones enteras generales y para h²⁰≥i¹¹ suponiendo el cupo, la codificación y la separación. Lean 4.32.2, `#print axioms` sin `sorryAx`. Quedan fuera de estos archivos la justificación de los recuentos, su enlace con los códigos reales, el cálculo de logaritmos y la deducción real para β variable.

Para reproducir desde esta carpeta sin alterar el lote guardado se puede ejecutar

```sh
python3 -B control_retorno_estrecho.py
python3 -B verificar_retorno_estrecho.py
```
