# Tritonas, Gatas y Ratón · Qué cambia al mover el reloj

14 de diciembre de 2026 · [Método](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [SQLite](VARIACIONES.md) · [Recorrido](RECORRIDO.md)

En H=26, conceder cuatro pasos más elimina **271214 preguntas** de las 1163993 abiertas. La contribución exclusiva de los empates baja en 5416. El saldo esconde 5160 empates nuevos y 10576 anteriores que ahora tienen también adelanto.

Se reconstruyen las reglas de las fichas del día y se ensayan en los mismos enteros con tres cortes. Se usa T sobre positivos, x/2 en los pares y (3x+1)/2 en los impares, continuando tras 1 salvo recorte explícito. Los pesos cuentan las entradas impares en [0,i). Un voto por origen dentro de cada fila. Las proporciones son condicionales a la población indicada.

**Lectura de las tablas.** A y B cuentan aciertos de la fórmula anterior al principio y al cambiar la condición. C y D cuentan la unión con la regla adicional en esos dos cortes. Quedan N−C y N−D. El cambio de aporte es (D−B)−(C−A). En [afirmaciones.db](../../afirmaciones.db), `fase3variaciones` guarda cada corte con ambas reglas, intersección, ganancia, huecos y precisión. La vista `fase3abcd` forma los 290 cruces de las 16 series de esta ficha y otros 223 en [la transferencia del quinto paso](CINCO_PASOS.md). Para estas series, `fase3movimientos` conserva la cantidad y el menor testigo de cada transición. El código 0 indica ninguna, 1 sólo fórmula, 2 sólo regla adicional y 3 ambas. Los cruces nunca mezclan bandas ni muestras.

Las visitas se siguen en [plazos de fusión](PLAZOS_FUSION.md), [primeras visitas físicas](PRIMERAS_VISITAS.md) y [la transferencia al prefijo](ESCALA_PREFIJO.md#abcd-al-mover-el-corte). Esta última ficha amplía el censo hasta H=256. Sus 227 cruces conservan el primer testigo según el orden de paridades. Los [doce cruces de levantamientos](LEVANTAMIENTOS.md#fase-3-al-cambiar-el-levantamiento) varían el origen dentro de la misma clase. Las [dos firmas del quinto paso](ADELANTO_QUINTO.md) separan las contribuciones de 4070 y 4232 en 564 cruces y miden los avisos prematuros al suprimir una cifra ternaria en otros 72. El [adelanto de cuatro frente a uno](ADELANTO_CUATRO.md#tablas-abcd-de-fase-3) añade 60 cruces por fecha, separados de los cruces por clase. Para [el tamaño de la visitante](TAMANO_VISITANTE.md#tablas-abcd-de-fase-3) se vuelve a contar por clase. En 576 cruces se fija la primera fecha y se varía la proporción permitida. Para [el límite físico](ROTACION_VISITA.md#tablas-abcd-de-fase-3) hay otros 33 cruces por fecha de salida, con cortes en millonésimas. Incluir el representante mínimo conserva los 33 cruces de esa familia. El [calendario de uno](CALENDARIO_UNO.md#tablas-abcd-de-fase-3) agrega 42 cruces por plazo hasta la fusión y 126 por precisión disponible en el origen. El [reloj de cuatro](RELOJ_CUATRO.md#tablas-abcd-de-fase-3) añade 134 cruces de fechas, firmas y coste del empate. La [transferencia hasta 2⁴⁰⁹⁶](CUPO_RESTO.md#tablas-abcd-de-fase-3) añade 165 cruces de coste por impares, longitud de los bloques y exponente del recuento. [Las dos primeras fechas](FECHAS_JUNTAS.md#tablas-abcd-de-fase-3) añaden 116 cruces por coste del par, distancia a cuatro y plazo libre de uno. Las [visitas intermedias](INTERMEDIAS.md#tablas-abcd-de-fase-3) añaden 178 cruces por repetición, plazo por patrón y detección del ahorro. Al [fijar también la primera fecha de uno](PATRON_UNO.md#tablas-abcd-de-fase-3) se añaden 370 cruces por plazo, últimas seis decisiones y anticipación. De 2978 fechas hasta 8192 quedan 34 sin garantía con cinco decisiones libres y ninguna con seis. Los [sitios separados y las correcciones](SITIOS_UNO.md#tablas-abcd-de-fase-3) añaden 514 cruces. Con tres sitios prefijados quedan 448 fechas sin garantía. Con una lectura quedan cuatro.

Los [retornos a la franja estrecha](RETORNO_ESTRECHO.md#tablas-abcd-de-fase-3) añaden 46 cruces. Para las 4096 longitudes de 4096 a 8191, la mejor malla medida deja 1685 preguntas antes de uno y 1896 antes de cuatro. Con separación hasta 2^65536, en otra población de 2189 longitudes queda una fuera de la garantía.

La [frecuencia de cuatro](FRECUENCIA_CUATRO.md#tablas-abcd-de-fase-3) añade 182 cruces. Entre las 8192 máscaras de 85 a 218, al exigir cuatro visitas en 64 fechas, la fórmula desde 85 cubre 5376 y la unión de todos los inicios cubre 7399. Quedan 793. Los umbrales para tramos largos de un origen fijo se evalúan por separado.

Al [mantener el total de visitas](ORDEN_CUATRO.md#tablas-abcd-de-fase-3) se añaden 660 cruces. De las 793 pendientes en 64, al pasar a 66 se cubren 225 y quedan 568. Las 105 con siete visitas se cubren en ese paso.

En [las visitas y los pares](PAREJAS_LOCALES.md#tablas-abcd-de-fase-3) se añaden 144 cruces. En g=2374 las cotas separadas y conjuntas descartan 336 y 611 umbrales altos de P/V. Quedan 665 y 390. El ensayo sobre máscaras cortas se registra aparte. La [comparación de márgenes](MARGEN_CORTES.md#tabla-abcd-de-fase-3) añade 35 cruces y muestra que para g=2374 la conclusión aritmética ya se obtiene sin consultar las visitas. En g=2373 las reglas de pares descartan 324 y 609 umbrales altos de 1001.

Al [conservar el estado al partir](ENLACE_CORTES.md#tablas-abcd-de-fase-3) se añaden 442 cruces. En g=2373 el nuevo exponente general cubre los 1001 umbrales altos. En g=2372 quedan 395. En el ensayo con 990 longitudes y 65536 bits se distinguen los 111 votos que añade el enlace de los otros ocho que se ganan al acortar la palabra.

Al [reservar pasado y futuro](VENTANAS_INTERIORES.md#tablas-abcd-de-fase-3) se añaden 906 cruces. En g=2372 se comprueban también las 476131 longitudes entre 276214 y 752344. Al conservar ocho cifras de ahorro, los dos filtros de tamaño dejan abiertas 235810 frente a las 463850 anteriores. Con esa regla, la última es 521817.

En [el lugar del corte largo](ITINERARIOS.md#tablas-abcd-de-fase-3) se añaden 58 cruces y se conservan las decisiones de todas las longitudes. En g=2372 quedan 98686. Usando potencias de dos para el tramo final, pasar de 103 a 128 pasos de enlace gana 31 longitudes y pierde seis. Usando 32 cifras fraccionarias en la escala del recuento y el mismo umbral gana 2708 y no pierde ninguna.

[Una fase para toda la palabra](FASE_CONSTANTE.md#tablas-abcd-de-fase-3) añade 68 cruces. Partiendo de 98686 longitudes pendientes, limitar la fase de entrada de tres cortos deja 94243, trasladar la franja al tramo final deja 93022 y exigir allí una fase común deja 84571. Una sola fase desde el comienzo deja 29609. Con este último método se cubren todos los restos desde 315967.

[Cuántos sitios caben por palabra](CONTINUACIONES.md#tablas-abcd-de-fase-3) añade 53 cruces. En g=2372 las 29609 preguntas pendientes pasan a cero con hasta cuatro sitios por palabra y hasta 52 pasos de observación. Con tres sitios y margen queda sólo L=286196. El límite de ocho eleva la exclusión por tamaño hasta L=276306.

[La terna terminal](TERMINAL.md#abcd-en-las-908-longitudes) añade cuatro cruces. En las 908 longitudes pendientes con dos sitios y sin margen se recuperan 432 al guardar el resto y 571 con la terna. Con tres sitios ya se cubre el tramo completo.

## Selección de Tritonas

Como en [plazo logarítmico](PLAZO_LOGARITMICO.md), x≡8 módulo 12 y 2ᴴ≤x<2^(H+1). Para K=H,H+1,H+4, h es el mínimo entre K y la primera llegada a 1 de algún lado de (x,3x+2). Se compara la pareja a fecha h con (z,3z+2) a fecha j, en cualquier orden, z positivo y congruente con 2 módulo 3. En `abc_tritonas` F es adelanto (j<h, incluso z>x). Se añade el empate (j=h con z<x), aunque ya se conozca un adelanto. Una pregunta abierta exige todavía comprobar el acuerdo de llegadas. No indica divergencia.

| H | K | N | A | B | C | D | Quedan al inicio | Quedan al final | Cambio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|17|18|10923|6599|6911|6670|6980|4253|3943|−2|
|17|21|10923|6599|7658|6670|7727|4253|3196|−2|
|24|25|1398101|1057145|1079422|1064419|1086306|333682|311795|−390|
|24|28|1398101|1057145|1137881|1064419|1143743|333682|254358|−1412|
|26|27|5592405|4401999|4479137|4428412|4504125|1163993|1088280|−1425|
|26|30|5592405|4401999|4678629|4428412|4699626|1163993|892779|−5416|

Los censos completos son H=9,14,17,20,22,24,26. En 26 la cobertura ampliada pasa de 79,1862 % a 80,5400 % y 84,0359 %. Los tres cortes requieren 25 cifras bajas para decidir F, el empate o la unión dentro de la banda. La cobertura aumenta sin reducir esa precisión. Como el paso de la progresión es 12, coincidir en d>2 cifras equivale a distar un múltiplo de 2^(d−2) índices. Se verifica el período y el fracaso de la profundidad anterior.

La prolongación de ambos relojes conserva los adelantos y los empates al crecer h. Por eso la variación de la ganancia es exactamente la cantidad que pasa de 0 a 2 menos la que pasa de 2 a 3. De 26 a 30, x=67109828 conserva su empate con z=22369940 y adquiere adelanto con z=75498560 en j=27. El primer 0→2 es x=67125968. En K=30 los 2293084 empates incluyen 2272087 adelantos. Sólo los 20997 restantes amplían la cobertura.

### Bandas más altas

En `abc_tritonas_muestra` se toma **un entero por cada uno de 2048 estratos** de la lista ordenada de x. Los extremos de los estratos son ⌊iN/2048⌋. El desplazamiento en el estrato se fija con la permutación de 64 bits de [este control](control_bandas_fase3.py) aplicada a H·2⁴⁸+i y reducida módulo su longitud. N vale 357913941, 91625968981 y 1466015503701 respectivamente. Se conservan los mismos 2048 sitios al mover el reloj. Los conteos siguientes son sólo de la muestra.

| H | K | A | B | C | D | Quedan al inicio | Quedan al final | Cambio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|32|33|1738|1754|1745|1760|303|288|−1|
|32|36|1738|1813|1745|1816|303|232|−4|
|40|41|1870|1883|1872|1885|176|163|0|
|40|44|1870|1913|1872|1913|176|135|−2|
|44|45|1892|1903|1893|1904|155|144|0|
|44|48|1892|1932|1893|1932|155|116|−1|

## Empates y conservación de la prueba

[Empates](EMPATES.md) usa otra pareja de reglas. En `abc_empates` F pide un origen menor de S con los mismos dos sitios ordenados y ambos pesos iguales en K. Todos están en el primer bloque de tamaño 3·2ᴷ. Se añade Corto, un adelanto a fecha K con ambos sitios de x mayores que 2. Se continúa tras 1. Las filas son físicas, distintas de las densidades naturales a plazo fijo. La muestra se guarda aparte en `abc_empates_muestra`.

Para aislar qué añade relajar la firma, `abc_firmas` la compara con el empate libre en h. Si h<K, se comprueba que en estos censos no hay firma repetida en K. Tampoco pudo haberla en h porque se prolongaría. En `abc_herencia` F es firma repetida o Corto ahora y se añade lo ya certificado en H.

| Regla en H=26 | K | A | B | C | D | Quedan al final | Cambio |
|---|---:|---:|---:|---:|---:|---:|---:|
|Firma y Corto|27|348537|410345|4404137|4481230|1111175|15285|
|Firma y Corto|30|348537|615181|4404137|4680504|911901|9723|
|Firma y empate libre|27|348537|410345|1886865|1990425|3601980|41752|
|Firma y empate libre|30|348537|615181|1886865|2293084|3299321|139575|
|Conservar lo certificado|27|4404137|4481230|4404137|4481230|1111175|0|
|Conservar lo certificado|30|4404137|4680504|4404137|4680529|911876|25|

### Pérdidas de Corto

**Prueba.** Si Corto vale en H, el mismo testigo sigue dando coincidencia en H+t al sumar t a j. Por tanto Corto se pierde exactamente cuando un sitio cae en {1,2}. La pareja de fechas sigue acreditando un adelanto. Los dos puntos forman un ciclo, de modo que toda pérdida hasta H+4 está en el borde definido por tener un sitio en {1,2} en H+4.

Para v igual a x o a 3x+2, con p entradas impares en H+t, la desigualdad de pendientes da 3ᵖv≤2^(H+t)T^(H+t)v. Si el sitio cae en el borde, 3ᵖ≤2^(t+1) en el lado izquierdo y 3^(p+1)≤2^(t+1) en el derecho. Para t=4 bastan respectivamente tres y dos entradas impares. Invertir desde 1 y 2 con esos presupuestos agota el borde, comprobando en cada lado x≡8 módulo 12 y la banda. Para cada extremo un camino inverso queda fijado por las posiciones de sus pasos impares. Hay como máximo 2·(∑_{j=0}³ binom(H+4,j)+∑_{j=0}² binom(H+4,j)) candidatos antes de filtrar. La cota cúbica es escrita.

**Un solo paso.** El único sitio mayor que 2 que entra en el ciclo al paso siguiente es 4. El lado derecho tiene ya un impar en la segunda entrada pues x es múltiplo de cuatro. Alcanzar 4 exigiría 3·(3x+2)≤4·2ᴴ. Es imposible. Por la izquierda dos impares exceden esa cota y sin impares se requeriría x=4·2ᴴ. Con el único impar en r se obtiene

    2≤r<H,    3x+2ʳ=2^(H+2).

La condición x≡8 módulo 12 equivale entonces a 2^(H+2)−2ʳ≡6 módulo 9. Las potencias de 2 recorren 1,2,4,8,7,5 en ese módulo. Sólo cabe una clase de r módulo 6. Recíprocamente cada r admitido produce x de la banda, con valoración binaria r y con un solo impar hasta llegar a 4. Falta verificar Corto en H para que haya pérdida.

Los siete censos iniciales daban cero pérdidas en un paso. La prueba en alturas intermedias rompe esa regularidad. En H=13, x=10880, z=452, j=10 las dos parejas dan (4,2906). En H+1 dan (2,1453) con j=11. [Lean](HerenciaCorto.lean) certifica el criterio de pérdida, las restricciones de peso, la ecuación para un paso y este testigo. La criba módulo 9 y los recuentos son externos a Lean.

| H | Población del borde | Pérdidas de Corto +1 | Pérdidas +4 | Preguntas del borde con adelanto o empate en H, H+1, H+4 |
|---:|---:|---:|---:|---|
|13|12|1|4|8, 8, 8|
|26|72|0|25|42, 40, 37|
|32|128|0|59|66, 63, 59|
|40|239|2|128|100, 97, 88|
|44|312|2|179|122, 115, 110|

En `abc_borde` F es Corto actual y se añade Corto en H. La ganancia mide **todas las pérdidas de la banda** porque fuera del borde son imposibles. En `abc_borde_tritonas` las preguntas son sólo del borde. En H=44 los dos casos que pierden Corto en un paso son 23456242466816 y 23456247971840. [Tabla de las 36 bandas](evidencia_perdidas_fase3.txt). No sumar estas filas a las muestras ni a los censos.

## Visitas de Gatas y Ratón

Usamos xᵢ=Tⁱn, yᵢ=Tⁱ(n+1), pesos pᵢ y qᵢ. R es el primer retorno positivo a y=x+1 con p=q y H la primera fusión x=y con p=q. Se exige xᵢ≥n hasta H. M_R y M_H son máximos de ambos lados, incluido el extremo. Para el visitante se buscan 0<m<n y Tʲm=xᵢ. En las series de retorno y fusión el código de plazo 0 busca i<R, el 1 busca i<H y el 2 permite i≤H. Los máximos se conservan inclusivos.

**Poblaciones separadas.** Los índices 80, 88 y 107 son las 6, 46 y 6077 palabras de [primera fusión](FINAL_VECINAS.md) con 2M_H≤17n hasta H=107. Se toma el menor representante positivo por palabra. Los índices 1, 2 y 3 ensayan otras alturas. Se toman las primeras 33 vueltas de las [rotaciones de un paso](UN_PASO.md), [cuatro pasos](MARGEN_VISITA.md) y [fusión](control_fusion.py), respectivamente. Se elige un n por palabra con resto cero módulo 27, 81 o 3⁴³. En la segunda se conservan las 21 vueltas que satisfacen v>25/8 al salir del puente. Se incluyen vueltas posteriores a las usadas para construir los ejemplos iniciales. No hay ponderación por frecuencia natural.

### Antes del retorno frente a antes de la fusión

En `abc_visitas` F admite un paso del visitante y se añaden de dos a cuatro. En `abc_cuatro` F admite de uno a tres y se añade el cuarto. Los resultados A/B/C/D de ambas coinciden en estas poblaciones. En `abc_afines_uno` se compara uno con hasta cuatro para el prefijo completo. En `abc_prefijo` se compara la visita afín de hasta cuatro con la física de hasta cuatro.

| Población | N | A con un paso | B con un paso | C hasta cuatro | D hasta cuatro | Quedan al inicio | Quedan al final | Cambio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|H=80|6|6|6|6|6|0|0|0|
|H=88|46|46|46|46|46|0|0|0|
|H=107|6077|6077|6077|6077|6077|0|0|0|
|1 · 2048/243|33|25|33|33|33|0|0|−8|
|2 · 256/27|21|0|21|2|21|19|0|−2|
|3 · 12|33|0|6|0|6|33|27|0|

Incluir la fusión no cambia los aciertos observados. Las 6129 clases bajo 17n/2 admiten incluso un visitante afín de un paso antes de R. La tercera vuelta de la población 1 ya exige cuatro pasos antes de R. Esta comprobación por clase no establece una garantía universal de un paso.

**Altura y visita son preguntas distintas.** En `abc_margen_uno` se evalúa la condición suficiente [correspondiente al plazo](UN_PASO.md), 243M_R<2048n+2878 o M_H<12n+8. Se añade la visita física de un paso. En `abc_margen_cuatro` se evalúa 27M<256n+462 hasta cada extremo y se añade la visita física de hasta cuatro. En la primera serie cambia también la cota por definición del criterio. Para aislar sólo el reloj se usa la tabla anterior.

| Regla y población | N | A | B | C | D | Quedan al final | Cambio |
|---|---:|---:|---:|---:|---:|---:|---:|
|Un paso, H=80|6|0|6|6|6|0|−6|
|Un paso, H=107|6077|4285|6077|6077|6077|0|−1792|
|Cuatro pasos, 2|21|2|2|2|21|0|19|
|Cuatro pasos, 3|33|0|0|0|6|27|6|

### La fecha del prefijo

Ahora el plazo es la fecha i inclusiva y se mantiene fija la primera fusión. Para n=r+2ⁱt, 0≤r<2ⁱ, se invierte desde X=xᵢ−3ᵖᵢt. Con j≤i inversiones, de ellas a impares, se exige 0<m₀<r, a≤pᵢ y b=2ʲ3^(pᵢ−a)≤2ⁱ. Entonces m₀+bt es menor para todo t≥0 y llega a xᵢ en j pasos por el levantamiento binario. El presupuesto en `abc_afines` pasa de cuatro a doce. En `abc_forma` se contrasta la forma de [cuatro pasos](VISITA_CUATRO.md) con cualquier visita física de hasta cuatro. La forma exige q=p+1, y=3x+11, x≡20 módulo 27 y m=(16x−23)/27<n.

| H=107, N=6077 | Corte inicial | Corte nuevo | A | B | C | D | Quedan al final | Cambio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|Afines|27|28|0|5844|75|5919|158|0|
|Afines|27|35|0|5846|75|5921|156|0|
|Afines|27|66|0|6077|75|6077|0|−75|
|Forma|27|28|0|5844|2659|5940|137|−2563|
|Forma|27|35|0|5845|2659|5942|135|−2562|
|Forma|27|66|0|6077|2659|6077|0|−2659|

Aquí el saldo cero en 27→28 y 27→35 corresponde a **los mismos 75**. Los 75 pasan de 2 a 2 y en 66 de 2 a 3. El menor es 409856750141478375335269391355. El [quinto paso](CINCO_PASOS.md) resuelve los 75 en i=26 y se transfiere a H=126. No se deduce un límite universal de la meseta.

## Los ocho vecinos de Ratón y Leonas

En [la salida de la racha impar](SALIDA_OCHO.md) cada voto de `abc_vecinos` identifica un padre. La primera regla pide visitante de distancia k exacta. La segunda acepta cualquier distancia desde 1 hasta k. La comparación horizontal en k=3 recupera cinco padres que quedarían fuera con el tercero solo. Es una comparación de disponibilidad. La reunión efectiva se cuenta en `cruce_salida`, con densidad natural relativa.

En [el primer corte directo](CORTE_EXACTO.md), `abc_espera29` compara la disponibilidad de F con la terna en el instante 154. Los dos padres tienen las mismas cantidades sin F y se conserva el índice de cada caso para comprobar si las posiciones coinciden.

## Reproducción y alcance

* [Censo C++](bandas_fase3.cpp), [contraste independiente](control_bandas_fase3.py) y [salida](evidencia_bandas_fase3.txt). Se invierte desde el primer sitio y se comprueba el otro por bloques binarios. Un antecesor múltiplo de tres sólo tiene antecesores múltiplos de tres. Tras un adelanto, si faltan d pasos hasta un posible empate, se descarta w cuando (w+1)(2/3)ᵈ supera el límite del origen más uno. Para H≤44 y K≤48, Tᴷ(v)+1≤(3/2)ᴷ(v+1) acota cada extremo por 3⁴⁹·2⁴⁵ tras multiplicar por 2ᴷ. Se usan enteros de 128 bits, o 64 con cota previa. Se invirtió desde el segundo sitio en todos los casos de H=9,14 y en bordes y testigos de las bandas mayores. Se cotejó además el barrido directo de z en H=3,…,6.
* [Inversión desde el ciclo](control_borde_fase3.py) y [contraste](evidencia_borde_fase3.txt) de los siete censos. La [extensión](control_perdidas_fase3.py) conserva los 3797 casos del borde de las 36 bandas. Lean 4.32.2 verificó los ocho enunciados consultados en HerenciaCorto con propext, Classical.choice y Quot.sound como únicos axiomas en conjunto.
* [Visitas](control_visitas_fase3.py) y [resultados](evidencia_visitas_fase3.txt). Para j≤4 se confrontan las inversas físicas con los 2ʲ residuos posibles del visitante. Se cruzan los doce puntos de prefijos de hasta doce pasos con la serie anterior `picos_vecinas` en SQLite. Las tablas son conteos exactos de las poblaciones indicadas y no una formalización de los barridos.

Para reproducir desde esta carpeta, usar un directorio temporal. El primer bucle realiza los censos completos y puede tardar varios minutos. Para consultar los datos ya disponibles basta [el lector de SQLite](VARIACIONES.md).

```bash
d=$(mktemp -d)
g++ -O3 -std=c++17 -fopenmp bandas_fase3.cpp -o "$d/bandas"
for h in 9 14 17 20 22 24 26; do "$d/bandas" "$h" 0 "$d/b$h"; done
for h in 32 40 44; do "$d/bandas" "$h" 2048 "$d/b$h"; done
python3 -B control_bandas_fase3.py --binarios "$d" --destino "$d"
python3 -B control_borde_fase3.py --bandas "$d/bandas_20261214.jsonl"
python3 -B control_perdidas_fase3.py --programa "$d/bandas" --bandas "$d/bandas_20261214.jsonl" --desde 9 --hasta 44 --salida "$d/borde_20261214.jsonl"
python3 -B control_visitas_fase3.py --vueltas 33 --base ../../afirmaciones.db --salida "$d/visitas_20261214.jsonl"
python3 -B verificar_variaciones.py --solo-base
```

En [las primeras ternas](COPA_17.md), `abc_copa17` mantiene fijos los dos restos de W módulo 131072. Del paso 16 al 17 la copa añade 4005 padres en 11111 y 3100 en 33333. En el segundo hay además 1915 que ya tenían F.

En [el borde de los bloques](BLOQUES_SIN_TOPE.md#la-frontera-s0), `abc_bloques` fija cinco bloques con s=0 y compara los cortes 1, 5, 6 y 20 desde 16. En cinco padres la terna ya funciona en el primer paso y F se incorpora en el sexto.

En [la primera ruptura](PRIMERA_RUPTURA.md#conteo-exacto-en-los-padres), `abc_ruptura` compara las mismas 6800 progresiones de cada racha inicial tras leer el primer par y tras leer el segundo. En s=1 hay 2895 con sólo F, cinco con sólo terna y 75 con ambas en el corte 19.

En [visitantes desplazados](DESPLAZADOS.md#resultado-en-los-diez-cruces), `cruce_desplazados` compara la cobertura previa con la regla de distancias en `fase3conteos`. El plazo guarda el radio. El índice es la longitud de lectura para la reunión a partir del corte 16.

En [la copa de los radios mínimos](COPA_RADIOS.md), la serie `cruce_radios` de `fase3conteos` fija un visitante por padre restante. Se filtran los solapes antes de contar. Por eso la columna de ambas reglas es cero.

En [el enlace antes del descenso](ENLACE_PREVIO.md), la serie `plazos_adelanto` de `fase3conteos` compara los padres con testigo entre ocho niveles y con visitante directo libre. El índice es el reloj máximo del origen. La unidad es el padre con algún testigo.

En [los prefijos vivos](FRACCION_EN_PIE.md), `cruce_en_pie` conserva la población del nuevo corte al medir las visitas anteriores. Sobre esa misma población [el reloj uno](VEINTIOCHO_UN_PASO.md) da `cruce_un_paso`. Ambos cruces se consultan en `fase3conteos`.

En [reloj_minimo](RELOJ_MINIMO.md) se acota el reloj del menor en dos fechas del mismo origen. En [prefijos_pip](PREFIJOS_PIP.md) se cruzan las reglas del prefijo con la cobertura anterior en quince grupos disjuntos. Ambas series se consultan en `fase3conteos`.

Los veinte grupos de [tercera_pip](CUATRO_ENTRADAS_PIP.md) distinguen las palabras que aportan primera visita. La cobertura anterior se descuenta por el sitio del mismo origen. Las diferencias nuevas se suman aunque una palabra prolongue a otra.

[niveles_pip](CRUCE_NIVELES_PIP.md) compara las dos vías de reunión a 21 pasos desde PI. Las tres filas separan los padres por nivel derecho y descuentan previamente toda reducción ya contabilizada en la misma progresión.

En [minimos_extremos](MINIMOS_EXTREMOS.md) las dos condiciones se prueban en los dos sitios del paso anterior a la reunión. En [treinta_calendarios](TREINTA_CALENDARIOS.md) la unidad cambia a densidad en los padres. Sólo los aumentos de la segunda serie se suman a la unión previa.

En [enlaces_posteriores](ENLACES_POSTERIORES.md) el corte H de altura se mantiene fijo al comparar las reuniones hasta 25 y hasta H. En H=30 hay 4990742 y 10090254 entre los mismos 44665360 restos. El [cociente de continuaciones](COCIENTE_VIVAS.md) conserva el peso al variar la longitud restante.

[paso_ternario](PASO_TERNARIO.md) pondera por igual las nueve extensiones de cada clase en pie en 16, 19 o 30. [dos_destinos](DOS_DESTINOS.md) compara sobre los 6800 padres la base hasta 30 con su unión con las visitas de menores a n y a 3n+2, abriendo ambos tipos de cifras. Las dos tablas se solapan.

[plazo_quinto](PLAZO_QUINTO.md) cruza el margen de pesos con la ausencia de encuentro en el plazo. [tres_sitios](TRES_SITIOS.md) registra las etapas de incorporación de visitas, con la misma extensión de las cifras del origen en las tres etapas.

[terminos_salidas](TERMINOS_SALIDAS.md) compara a igual plazo la distancia uno con el conjunto de todas las distancias inferiores disponibles. Los huecos de la unión cuentan términos distintos.

[saltos_simultaneos](SALTOS_SIMULTANEOS.md) compara equilibrio y reunión física a distancia libre. [espera_rama](ESPERA_RAMA.md) mide la ganancia de saltos indirectos frente a dar el máximo de pasos al primer par.
