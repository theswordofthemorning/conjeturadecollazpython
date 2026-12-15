# Gatas y Ratón · Cuánto cuesta que las primeras visitas coincidan

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Calendario de uno](CALENDARIO_UNO.md) · [Adelanto de cuatro](ADELANTO_CUATRO.md) · [SQLite](VARIACIONES.md)

**Si se fija la primera fecha de uno y se exige que cuatro llegue por primera vez ese mismo día, el mínimo de pasos hasta la fusión aumenta en 19, 27, 38, 46, 57 o 65.** Esto vale desde i=384 cuando el empate es posible. Hasta 4096 se puede empatar en 537 de las 1370 fechas de uno. En las otras 833 toda realización de uno en esa fecha ya recibió una visita anterior de hasta cuatro pasos.

## Pregunta y alcance

T(x)=x/2 en pares y (3x+1)/2 en impares positivos, continuando tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1), pⱼ y qⱼ las cantidades de entradas impares respectivas en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H. La primera fecha τ_J es el menor i≤H con 0<u<n y Tʲu=xᵢ para algún j≤min(i,J). En el marco existen ambas visitas por la [marca de uno](UN_PASO.md).

Se fija i y se varían los orígenes n. Escribimos d₁ para el mínimo de H−i con τ₁=i, y d₌ para el mínimo con τ₁=τ₄=i. La diferencia entre estos dos mínimos mide el coste de añadir la condición. Los orígenes que alcanzan los mínimos pueden ser distintos.

* Para **todos los orígenes positivos** se decide la existencia del empate y del adelanto estricto en 22≤i≤1617915882. No caben primeras visitas hasta 21. Desde 384 también se decide d₁ en esa población. La prueba hasta el tope indicado no usa Rhin.
* Si se pide existencia para **n arbitrariamente grande** a fecha fija, rigen las mismas leyes sin límite superior en i. El mínimo es el menor presupuesto d que admite tales ejemplos con H≤i+d.
* Para la población n≥2ⁱ sin límite superior de fecha se obtiene la misma conclusión usando la [premisa de Rhin](CALENDARIO_UNO.md#la-premisa-de-rhin-y-su-alcance). Sigue fuera el caso general n<2ⁱ más allá del tope.

Al [fijar las dos fechas](FECHAS_JUNTAS.md) se obtiene el coste de cada adelanto estricto y se puede elegir uno de hasta 354 pasos sin perder el mínimo desde i=123.

## Calendario completo de cuatro

Sea p el mínimo entero con 3ᵖ>2ⁱ y S=3ᵖ/2ⁱ. Como todos los intervalos se sitúan entre 1 y 3, ningún otro p puede servir. Ninguna desigualdad de la tabla admite igualdad.

| Primera fecha i | Intervalo abierto de S | Mínimo de H−i |
|---|---|---|
| τ₄<τ₁ | (3/2, 12393/8192) | 41 |
| τ₄=τ₁ | (1, 4131/4096) | 61 |
| τ₄=τ₁ | (65536/59049, 37179/32768) | 77 u 85 |
| τ₄=τ₁ | (19683/16384, 334611/262144) | 74, 82 o 93 |
| τ₄=τ₁ | (1024/729, 3/2) | 41, 52, 60 o 71 |

Fuera de la unión no existe primera visita de cuatro en i. En el adelanto estricto, al alcanzar H=i+41 se tiene τ₁=i+18. Para el empate se elige el menor d cuya ventana contiene S en la lista de doce `juntas` de [CostesSimultaneos.lean](CostesSimultaneos.lean). La notación `tramo d a b c e` corresponde a (a/b,c/e).

El peor mínimo es **93**. La primera fecha que lo exige es i=98, p=62, H=191, con dos firmas posibles. En i=434, p=274, el plazo de uno es 28 y el del empate es 93. Los [testigos](evidencia_reloj_cuatro.txt) incluyen un n por firma en ambas fechas. Estos plazos mínimos no acotan el tiempo de cada origen.

## Por qué se pueden usar las pendientes

Escribamos Wⱼ=3^(pⱼ)/2ʲ. Hasta la primera visita de cuatro no hubo visita anterior de uno. En 3≤j≤min(H,i+150) se necesita Wⱼ>1, y además Wⱼ>3/2 cuando xⱼ≡2 módulo tres y hasta j sigue faltando uno. La [cota de coste](CostoEscala.lean) da

    Wⱼ ≤ xⱼ/n,      (3n−j)xⱼ ≤ 3n² Wⱼ.

Si se separan las potencias de tres y dos por un factor de al menos (G+1)/G, basta (G+1)j<3n. Se compara con 1 usando j y con 3/2 usando j−1. Para i≤72, n≥1989627 y j≤222 se usa G=500, con las fracciones vecinas 53/84 y 94/149. Si i>72, [el resto de 72 cifras](ESCALA_PREFIJO.md) es al menos 6·10¹⁸ porque falta uno hasta 72. Así n≥6·10¹⁸ y se puede usar G=10¹⁰ hasta j=1617916032. Se reservan 150 pasos de continuación. [VentanaFisica.lean](VentanaFisica.lean) prueba estas desigualdades. El mismo argumento cubre la ventana de i−16 a i+43 del calendario de uno y permite incluir los n<2ⁱ hasta el tope anunciado.

Para n arbitrariamente grande basta fijar una de las finitas palabras hasta min(H,i+150) que aparezca con n arbitrariamente grande. El cociente de alturas tiende a la pendiente. Las igualdades con 1 y 3/2 están excluidas en las fechas usadas. Para n≥2ⁱ con la premisa externa se aplica [AlturaUmbral](AlturaUmbral.lean) y 2(i+150)¹⁵<2ⁱ desde 384. La última desigualdad vale en 384 y el cociente entre términos izquierdos sucesivos es menor que dos.

## El adelanto estricto

Al ser τ₄=i<τ₁ se llega a la marca (0,11,47) de [cuatro](ADELANTO_CUATRO.md). El extremo superior sale de 24576xᵢ+41703≤37179n. La cota inferior de pendiente usa la ausencia de uno. [RelojCuatro.lean](RelojCuatro.lean) comprueba la cota superior, el plazo de al menos 41 y la fecha de uno con igualdad. También distingue los dos lados de 3/2 para i≥384, n≥2ⁱ y la premisa de separación.

Para construir cada fecha se usa la [salida V seguida de F](ROTACION_VISITA.md#una-construcción-para-los-dos-extremos). V tiene nueve pasos y peso seis. La pendiente W de entrada se recupera por W=512S/729. Entonces 1/β<W<17/16. El ajuste de bloques descrito más abajo produce esa W y esa fecha. No hay candidato estricto antes de i=85. La inversa de cuatro tiene ganancia 27/16, estrictamente mayor que S, mientras que la de uno tiene ganancia 3/2. La cola F realiza la fusión en 41 pasos.

## Las siete firmas de empate

Se guarda z=1+pⱼ−qⱼ, c=yⱼ−3xⱼ para z=0 y c=3^(z−1)yⱼ−xⱼ para z≥1, junto con t=xⱼ mod 81. Las siete firmas de [Simultanea](Simultanea.lean) son necesarias. Los siguientes intervalos abiertos son también suficientes para la firma indicada, variando n. El control toma los extremos exactos.

| Firma (z,c,t) | Valores posibles de S |
|---|---|
| (0,7,38) | (1, 4131/4096) |
| (0,11,5), (0,11,38) y (1,3,5) | (65536/59049, 37179/32768) |
| (0,11,47) | (65536/59049, 37179/32768), (19683/16384, 334611/262144) y (729/512, 3/2) |
| (0,11,59) | (19683/16384, 334611/262144) |
| (0,14,47) | (1024/729, 3011499/2097152) y (387420489/268435456, 1088/729) |

### Descarte por ambos extremos

El [control exacto](control_reloj_cuatro.py) opera con intervalos abiertos de fracciones. Sólo se unen cuando tienen intersección no vacía. La entrada izquierda a fija la derecha (a+c) mod 2. Se usa la transición de [Encierro](Encierro.lean), t pasa a 41(3ᵃt+a) mod 81 y W se multiplica por 3ᵃ/2. Se imponen W>1 y W<17/2, rebajando el techo a 17/6 si z=0 por la pendiente derecha. La igualdad con los techos es imposible por sus factores primos.

1. Antes de la visita se proyectan las 157 filas de [MarcaCuatroDatos](MarcaCuatroDatos.lean) en sus 102 ternas. En i−90 se permiten todas y se avanza 90 veces, exigiendo W>3/2 ante un resto 2 módulo tres mientras falta uno. Sólo en el último paso se admite una de las siete firmas, con entrada par y W<3/2. En 22≤i≤110 se parte directamente de (2,4,44) y 3¹⁴/2²¹ en la fecha 21. Se comprueba que cada firma que puede quedar en esas fechas tras el descarte de continuaciones pertenece a los intervalos de la tabla.
2. Hay una [marca obligada de uno](UnaMarca.lean) en w≤H−4. Como ya admite una visita de uno, w≥i. En w se permite (z,c)=(0,2) con 1<W<532/500. Para cada retroceso se admiten las transiciones entre pares de las 190 ternas anteriores a esa marca. Se olvida el resto posterior a i, se multiplica W por 2/3ᵃ y se recorta por suelo y techo.
3. Para H−i≤d basta llegar a la marca en a lo sumo d−4 pasos. Se vuelve a admitir la marca en cada capa de retroceso. Para cada d de 4 a 93 y cada firma se intersectan las alturas anteriores y posteriores. En las fechas cortas, una vez fijados S y la firma, la cota posterior por plazo es la misma.
4. Para excluir cualquier plazo mayor, se repite el retroceso desde una capa que admite **todos** los pares previos con toda la banda entre suelo y techo. Tras 150 retrocesos se cubre tanto a quien ya pasó por la marca como a quien aún no la alcanzó. Al intersectar con la entrada se recuperan exactamente los intervalos alcanzados a 93 para cada firma. Así se controla el caso de H sin tope.

### Realización y ajuste de la fecha

Cada una de las [32 rutas](rutas_simultaneas.txt) da una palabra P de longitud a lo sumo 55 hasta la visita y una cola Q de hasta 93 entradas. Se empieza en (0,7,37) con βR/α<W<R, donde R=17/16, α=3¹²/2¹⁹ y β=3¹⁷/2²⁷. Se verifican el marco a nivel de pendientes, el resto y la igualdad final de pesos y sitios. La diferencia c es positiva hasta el último paso, que termina en (1,0) para (z,c). Antes del sitio se exige que la pendiente supere todas las ganancias inversas 3ᵉ/2ʲ para j≤4. Se invierte por las ramas v↦2v y, para v≡2 módulo tres, v↦(2v−1)/3. La disponibilidad de esas ramas sólo usa t. En el sitio se exige resto 2 módulo tres y pendiente menor que 3/2. La unión hasta cada plazo y para cada firma coincide con el descarte. Las doce ventanas de Lean conservan la unión por fecha al olvidar la firma.

Para sincronizar, con v=i−|P| y a=p−peso(P), se necesita W=3ᵃ/2ᵛ. Se toman k=8a−5v bloques de la [rotación](CALENDARIO_UNO.md#construcción-y-cantidad-de-clases), empezando por U y usando U si la siguiente subida queda bajo R o D en otro caso. Cada bloque aporta una unidad a k. La razón entre la pendiente construida y la buscada es una potencia entera de α/β. Ambas están en [βR/α,R), así que coinciden y por factorización se recuperan v y a. Los bloques previos excluyen hasta cinco pasos por [BloquesRotacion](BloquesRotacion.lean).

En las fechas cortas se pueden elegir por separado la entrada más corta y la cola mínima para la misma firma y S. Se vuelven a comprobar juntas. Siempre queda v≥19. Cuando sólo cabe la U inicial, en i=28, 33 y 47 según la firma, P empieza por 11, lo que completa el prefijo forzado de 21 entradas. Las palabras determinan clases módulo 2ᴴ. Para todo levantamiento suficientemente alto las desigualdades estrictas de pendientes se conservan en las alturas físicas. Una igualdad física anterior entre los lados con pesos distintos sería irreversible y no permitiría la fusión equilibrada.

## Los seis aumentos

Al cruzar las once ventanas de uno y las doce del empate se obtienen 13 parejas de mínimos. [CostesSimultaneos.lean](CostesSimultaneos.lean) trabaja con extremos multiplicados por 2⁹⁰·3⁶⁰. En cada pareja que se excluye, la intersección es vacía o está cubierta por una ventana de plazo menor de uno de los dos calendarios. El control en Python verifica las divisiones sin resto y recorre los 46 extremos de las rutas y de uno, además de los 45 intervalos entre extremos. El signo de cada comparación es constante dentro de cada intervalo. Los 13 pares se dan en intervalos de longitud positiva, por lo que se repiten infinitas veces en la población de orígenes arbitrariamente grandes por la [rotación irracional](CALENDARIO_UNO.md#las-once-ventanas).

| d₁ | d₌ | Aumento | Fechas entre 384 y 4096 |
|---:|---:|---:|---:|
|4|61|57|31|
|22|41|19|46|
|28|74|46|76|
|28|93|65|39|
|33|52|19|70|
|33|60|27|46|
|33|71|38|46|
|36|74|38|70|
|36|82|46|7|
|36|93|57|15|
|39|77|38|70|
|39|85|46|7|
|41|60|19|14|

Las duraciones son 19, 27, 2·19, 19+27, 3·19 y 2·19+27. La coincidencia con las longitudes de U y D es aritmética. Queda por decidir si siempre se puede transformar una realización óptima de uno en otra del empate mediante una operación local con esos bloques.

## Tablas A/B/C/D de Fase 3

La población de cada fila queda fija al mover el corte. A y B cuentan la fórmula al inicio y al final. C y D cuentan la unión con la segunda regla en ambos cortes. Las dos últimas columnas son N−C y N−D. En las tres series de [afirmaciones.db](../../afirmaciones.db) se guarda i en `fase3clases.resto`. Se cuentan fechas, con un voto por fecha.

### Todas las fechas de cuatro

En `abc_reloj_cuatro` se toman todas las fechas de 22 al índice. Se empieza con 41 pasos de margen después de la visita. La fórmula exige coincidencia y la segunda regla admite el adelanto estricto de cuatro. Al pasar de 92 a 93 en el índice 4096 aparecen 58 fechas nuevas. Las 3448 pendientes son imposibles aun sin límite de fusión.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|110|52|89|1|3|2|4|87|85|
|110|93|89|1|13|2|14|87|75|
|512|52|491|6|15|10|19|481|472|
|512|93|491|6|70|10|74|481|417|
|1100|52|1079|13|34|22|43|1057|1036|
|1100|93|1079|13|155|22|164|1057|915|
|4096|47|4075|50|50|85|85|3990|3990|
|4096|52|4075|50|128|85|163|3990|3912|
|4096|60|4075|50|194|85|229|3990|3846|
|4096|61|4075|50|229|85|264|3990|3811|
|4096|71|4075|50|279|85|314|3990|3761|
|4096|74|4075|50|441|85|476|3990|3599|
|4096|77|4075|50|518|85|553|3990|3522|
|4096|82|4075|50|526|85|561|3990|3514|
|4096|85|4075|50|534|85|569|3990|3506|
|4096|92|4075|50|534|85|569|3990|3506|
|4096|93|4075|50|592|85|627|3990|3448|

### Cuánto añade permitir todas las firmas

En `abc_simultaneas` se toman las fechas posibles de uno desde 384. Se empieza con 41 pasos de margen. La fórmula exige la firma (0,11,47) y la unión permite las siete. Con 93 pasos las otras firmas recuperan 77 fechas y quedan 833 imposibles para el empate.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|93|47|2|13|2|15|45|32|
|1100|93|264|9|86|9|100|255|164|
|4096|47|1370|46|46|46|46|1324|1324|
|4096|52|1370|46|116|46|116|1324|1254|
|4096|60|1370|46|176|46|176|1324|1194|
|4096|61|1370|46|176|46|207|1324|1163|
|4096|71|1370|46|176|46|253|1324|1117|
|4096|74|1370|46|322|46|399|1324|971|
|4096|77|1370|46|392|46|469|1324|901|
|4096|79|1370|46|392|46|469|1324|901|
|4096|82|1370|46|399|46|476|1324|894|
|4096|85|1370|46|406|46|483|1324|887|
|4096|92|1370|46|406|46|483|1324|887|
|4096|93|1370|46|460|46|537|1324|833|

### Aumento sobre el plazo de uno

En `abc_coste_empate` sólo se cuentan las fechas comunes desde 384. Se empieza en aumento cero. La fórmula admite los costes múltiplos de 19 y la segunda regla los que incluyen un sumando 27. Ambas respetan el corte. El último salto de 64 a 65 recupera las 39 fechas del par (28,93).

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|65|15|0|12|0|15|15|0|
|1100|65|100|0|69|0|100|100|0|
|4096|18|537|0|0|0|0|537|537|
|4096|19|537|0|130|0|130|537|407|
|4096|26|537|0|130|0|130|537|407|
|4096|27|537|0|130|0|176|537|361|
|4096|37|537|0|130|0|176|537|361|
|4096|38|537|0|316|0|362|537|175|
|4096|45|537|0|316|0|362|537|175|
|4096|46|537|0|316|0|452|537|85|
|4096|56|537|0|316|0|452|537|85|
|4096|57|537|0|362|0|498|537|39|
|4096|64|537|0|362|0|498|537|39|
|4096|65|537|0|362|0|537|537|0|

## Reproducción y límites

El [control](control_reloj_cuatro.py) produce el [lote](reloj_cuatro_20261214.jsonl) y la [evidencia](evidencia_reloj_cuatro.txt).

```bash
python3 -B control_reloj_cuatro.py --cortes 110 512 1100 4096 --fisico 4096 --salida reloj_cuatro_20261214.jsonl
```

El [contraste independiente de SQLite](verificar_reloj_cuatro.py) lee los extremos de Lean y usa productos enteros. Comprueba las 119701 etiquetas nuevas y la cobertura de 25215 observaciones del calendario de uno. Las 39258 ramas físicas de `fase3ramas` y las 3835 filas terminales de `fase3arbol` concuerdan en la separación de los dos casos y respetan el mínimo de fusión. En cada tabla hay 14 fechas que lo alcanzan. Se ejecuta con `python3 -B verificar_reloj_cuatro.py` una vez regenerada la base. En `abc_reloj_cuatro` y `abc_coste_empate` las reglas son excluyentes. En `abc_simultaneas` se incluye la firma individual en la unión de las siete.

Se levantó una palabra por cada una de las 1238 combinaciones simultáneas de fecha y firma y los 35 adelantos estrictos hasta 4096. Se comprobaron los dos lados con enteros, la primera fusión equilibrada, el marco y las visitas por inversión directa. También hay un testigo físico por ruta. El censo físico es finito. Las cotas, la construcción por rotación y el cierre por intervalos sustentan las conclusiones generales.

En Lean 4.32.2 se compila RelojCuatro después de AlturaUmbral, CotaFisica y DemoraExacta, luego VentanaFisica. CostesSimultaneos sólo necesita Init. Los `#print axioms` no usan sorryAx. La clasificación por rutas, su enlace con las ventanas y el argumento de rotación quedan en Python exacto y prueba escrita. El [recuento de ventanas](CUPO_RESTO.md) aplica estas firmas a la transferencia al representante mínimo. El caso universal sigue abierto.
