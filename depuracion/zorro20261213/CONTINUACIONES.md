# Gatas y Ratón · Cuántos sitios caben por palabra

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Fase constante](FASE_CONSTANTE.md) · [Tablas en SQLite](VARIACIONES.md)

**Se cierra la escala 2372.** Las 29609 preguntas pendientes pasan a cero. Una palabra más corta puede representar varios sitios distintos, pero sus continuaciones limitan cuántos. Con hasta tres sitios queda una pregunta en L=286196. Con cuatro se resuelve incluso sin el margen de 100 en el tramo nuevo. Permitir hasta ocho para la prueba de separación eleva el mínimo de L a 276307.

## Enunciado

Para n entero positivo tomar T(x)=x/2 en los pares y (3x+1)/2 en los impares, continuando después de 1. Poner xⱼ=Tʲn, yⱼ=Tʲ(n+1), con pⱼ y qⱼ las respectivas entradas impares en [0,j). Suponer xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H y fusión equilibrada x_H=y_H, p_H=q_H.

Una visita de J en j requiere Tᵃu=xⱼ para algún entero 0<u<n con 0≤a≤min(j,J). Escribir i para la primera de uno y h para la primera de cuatro. Sean r=n mod 2ⁱ y L mínimo no negativo con r≤1024·2ᴸ.

Si falta el [certificado de transferencia F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo), entonces

    L ≥ 276307,    r > 2^276316.

Para 0≤β≤1 con h≥i^β existen enteros a≥0 y 2^65536<q≤i tales que

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),
    α = max(1907/593, 500000β/52411−1).                                       (1)

Los logaritmos son naturales. Para obtener 1907/593 sin información sobre h tomar β=0. Es una condición necesaria. No se ha excluido la aproximación ni se ha probado que exista un fallo. La escala g se refiere al exponente 10000/g−1.

## De la palabra al sitio

El [resultado anterior](FASE_CONSTANTE.md#condición-necesaria-para-un-fallo) ya da (1) fuera de 276285≤L≤315966 y excluye L≤276284. Se estudia todo 276214≤L≤315966, incluidas las longitudes que ya tenían respuesta. Se conservan los comienzos j=21+u del [muestreo estrecho](ENLACE_CORTES.md#por-qué-se-ahorran-ocho-cifras). Cada fase y=3ʷ/2ᵘ satisface 1≤y<1+1/22160. En j la pendiente izquierda es y·3^(14+b)/2²¹ con b∈{0,1}.

Elegir l≥276206 y d≥0 con L=l+8+d. El código de longitud l conserva b, la terna (z,c,t) inicial y las l paridades izquierdas. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ si z=0 o c=3^(z−1)yⱼ−xⱼ si z≥1. Su recuento Z(l) usa [una sola fase desde el comienzo](FASE_CONSTANTE.md#una-sola-fase-de-entrada), con existencia de 64 pasos exteriores a cada lado. Todo se mide antes de i. Ahora d puede ser positivo.

### Diferencias posibles

Sea X=Tʲr el sitio del representante. Para comienzos con 10⁷j≤r se tiene

    U_b r ≤ X < U_b·(22161/22160)·(30000000/29999999) r,
    U_b=3^(14+b)/2²¹.

Si X≤Y tienen el mismo código, se conserva el resto módulo 81 desde la fecha 21 y las paridades comunes aseguran congruencia módulo 2ˡ. Luego Y−X=81·2ˡ·k. La [cota de distancia](AnchoRetorno.lean) con longitud l+d da Y−X<81·2^(l+d) para b=1. Para b=0 el ancho es tres veces menor. Así

    s=3^(1−b) k,    0≤s<2ᵈ.                                                   (2)

Durante las l paridades el término aditivo de Tˡ es el mismo. Si la palabra tiene p entradas impares, entonces TˡY−TˡX=3^(p+4) k. Sea E(l) el incremento desde 14 del exponente inferior en la [franja ancha](FASE_CONSTANTE.md#contar-al-abrir). La altura terminal tiene bit e=0 o 1, determinado por el código. Puesto que 14+b+p=14+E(l)+e,

    TˡY−TˡX = 3^(E(l)+e+3) s.                                                (3)

El factor tres de (2) es indispensable para usar la misma potencia en las dos alturas de entrada. La comprobación en [Continuaciones.lean](Continuaciones.lean) incluye ambas ramas.

### Contar las continuaciones

Para cada l se reserva un largo máximo B∈{32,40,46,52}. Se usa el diagrama de [190 ternas y dos alturas](RETORNO_ESTRECHO.md#contar-las-ventanas), con los filtros anchos en las fechas relativas de l−64 a l+B+64, ambas incluidas. Se admite fase variable en ese diagrama. Basta una condición necesaria. Como l>64, todo pasado usado aquí ya está dentro de la palabra. El futuro adicional se justifica más abajo.

Separar por el bit e en l. Sea Rₑ(P) el conjunto de restos de TˡX módulo 2ᴾ compatibles con alguna de esas trayectorias, para P≤B. Se cuentan restos distintos. No se exige que todos tengan un mismo estado inicial completo. Para formar Rₑ(B) se invierten las paridades desde el final. Un resto y módulo 2^(k−1) da 2y para la rama par o (2y−1)·3⁻¹ para la impar, módulo 2ᵏ. Para P menor se proyecta y se eliminan duplicados. Se conserva el horizonte de existencia B+64.

Rotar cada resto de Rₑ(P) multiplicándolo por la inversa de 3^(E(l)+e+3) módulo M=2ᴾ. Ordenar la lista resultante v en [0,M) y prolongarla con vⱼ₊ₙ=vⱼ+M si contiene n términos. Para 1≤m≤8 calcular

    Gₑ(m)=minⱼ (vⱼ₊ₘ−vⱼ)   si n>m,    Gₑ(m)=M en otro caso,
    G(m)=min(G₀(m),G₁(m)).

Si **2ᵈ≤G(m)**, un código representa a lo sumo m sitios distintos. En efecto, fijar el menor de los sitios como X. Por (2) y (3) los residuos rotados están dentro de 2ᵈ posiciones consecutivas, posiblemente cruzando el cero. Distintos sitios dan distintos s y 2ᵈ≤M, luego también distintos residuos. Con m+1 de ellos se tendrían dos puntos de la lista prolongada, separados por m índices, a distancia menor que 2ᵈ. Cuando n≤m la conclusión es inmediata. La igualdad 2ᵈ=G(m) se admite porque el límite en (2) es estricto.

## Del número de sitios al exponente

El [cálculo de fase constante](FASE_CONSTANTE.md#escala-y-error) entrega un entero zₗ con Z(l)≤zₗ·2^(S(l)−32), donde S(l)=⌊23715l/100000⌋. Se usa ese mismo entero sin volver a redondear el producto por m. Sea

    N = m zₗ·2^(S(l)−32),    K=25781(N+2)+l+22.                              (4)

Si K≤i se toman las muestras interiores de índices 1 a N+1. La última empieza a más tardar en 21+25781(N+1). Aun sumando l+116, su extremo queda antes de i. El pasado de 64 está disponible desde la primera muestra. El cálculo de K≤2^⌊(L−8)/3⌋ indicado abajo y r>512·2ᴸ garantizan 10⁷j≤r.

Se añade a cada código el rango del sitio entre sus realizaciones distintas en esas muestras. Hay a lo sumo m rangos por código y N etiquetas en total. Una repetición obliga a igualdad de sitios. En particular las paridades coinciden durante L−8 pasos aunque la palabra guardada tenga sólo l. Los dos índices extremos reciben las dos etiquetas reservadas. También se puede aplicar directamente el argumento de [repetición](CupoCorto.lean) a los N+1 índices interiores.

Si K>i se toma q=i−1. En ambos casos la [prueba de la brecha](ITINERARIOS.md#de-la-longitud-al-exponente) da, para λ=q log 2−a log 3>0,

    2^65536 < q ≤ i,    q+1 ≤ K,    2+1/λ > 2304·2ᴸ/(q+1).                    (5)

Para usar (5) basta certificar primero uno de los dos controles de tamaño siguientes, que implican K≤2^⌊(L−8)/3⌋ en este intervalo.

1. **Separación.** Si K≤2^65536 se descarta L. Esta prueba alcanza todo 276214≤L≤276306 con m≤8. El último caso usa l=276266, B=P=52, E(l)=174304, zₗ=21340069886 y m=8. Da d=32 y G(8)=4915867616≥4294967296. Por minimalidad de L resulta r>512·2ᴸ≥2^276316.
2. **Aproximación.** Si K^2500≤2^(593L), entonces 2ᴸ≥(q+1)^(2500/593). Usar (5) y restar dos da (1) para β=0. La variante con margen usa 593L+100 y la [desigualdad anterior](ITINERARIOS.md#cien-unidades-de-margen). Para L=286196 sirven l=286172, B=P=40, E(l)=180554, zₗ=57106308908 y m=4. Entonces d=16 y G(4)=3436800≥65536. La variante con tres sitios deja esa longitud pendiente incluso con margen.

En ambas pruebas se mayoriza K por (25781·m·zₗ·2¹³²+1)·2^(S(l)−164). Para la segunda se reutiliza la [tabla de 2500 raíces](ITINERARIOS.md#de-la-longitud-al-exponente) con el numerador correspondiente. Las cotas de separación se verifican directamente con enteros.

**En las 39753 longitudes del tramo nuevo basta m≤4, sin margen y sin heredar los votos anteriores**, eligiendo una ventana y un m por L para conseguir una de las dos pruebas. No hace falta que una misma elección sirva para todas. La rama de h se conserva de [ventanas interiores](VENTANAS_INTERIORES.md#del-código-al-tamaño). Tomar el mayor exponente, posiblemente con otro q.

## Tablas A/B/C/D de Fase 3

Se añaden 62 puntos y 53 cruces en [afirmaciones.db](../../afirmaciones.db). A y B dan la cobertura de la primera regla en la condición inicial y la variada. C y D dan la de la unión en esas condiciones. Los dos complementos son N−C y N−D. Cada L tiene un voto, sin ponderar por orígenes.

Se probaron l desde 276206 hasta 315958 en saltos de seis, añadiendo todos los l entre 276246 y 276276 para precisar la separación. Para l≤276276 se usa B=52. En los demás se busca el primer d de 2, 7 y 11 que permite pasar el control de tamaño con m=1 en L=l+8+d, con margen o por separación. Se asigna B=32, 40 o 46 respectivamente. Si ninguno sirve se usa 52. Esta elección sólo determina dónde se busca. Se exige por separado el control de las continuaciones y el de tamaño en toda longitud cubierta.

El parámetro de observación p toma los valores 0, 24, 32, 40, 46 y 52. En p=0 se conserva la fase constante. En los restantes se observa P=min(p,B). En todas las comparaciones de longitud se mantiene la cobertura anterior en 276214≤L≤752344, incluidas las exclusiones fuera del intervalo nuevo. La comprobación sin apoyo previo se hizo por separado en las 39753 longitudes.

### Cuántos sitios se permiten

En `abc_sitios_continuacion` el índice es el máximo de sitios por código. El corte es p. Se compara exigir uno con admitir cualquier m hasta el máximo indicado. Se usan las dos pruebas de tamaño con margen.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2|24|476131|446522|448524|446522|451167|29609|24964|
|2|32|476131|446522|453479|446522|460409|29609|15722|
|2|40|476131|446522|459490|446522|469158|29609|6973|
|2|46|476131|446522|461743|446522|473861|29609|2270|
|2|52|476131|446522|462816|446522|475391|29609|740|
|4|24|476131|446522|448524|446522|453501|29609|22630|
|4|32|476131|446522|453479|446522|464731|29609|11400|
|4|40|476131|446522|459490|446522|473104|29609|3027|
|4|46|476131|446522|461743|446522|476009|29609|122|
|4|52|476131|446522|462816|446522|476131|29609|0|
|8|24|476131|446522|448524|446522|453911|29609|22220|
|8|32|476131|446522|453479|446522|465265|29609|10866|
|8|40|476131|446522|459490|446522|473859|29609|2272|
|8|46|476131|446522|461743|446522|476120|29609|11|
|8|52|476131|446522|462816|446522|476131|29609|0|

Un solo sitio deja 13315 preguntas en el último nivel. Con hasta dos quedan 740. Con hasta cuatro se resuelven todas. En el límite de ocho quedaban once al observar 46 pasos. En ese caso las preguntas se distribuyen entre 280257 y 281775.

### Cuánto aporta el margen

En `abc_margen_continuacion` el índice fija p. El corte varía el máximo de sitios desde uno. Se compara 593L con 593L+100 al agregar las nuevas decisiones.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|32|2|476131|453141|459992|453479|460409|22652|15722|
|32|3|476131|453141|463391|453479|463755|22652|12376|
|32|4|476131|453141|464389|453479|464731|22652|11400|
|32|5|476131|453141|464671|453479|465004|22652|11127|
|32|6|476131|453141|464820|453479|465140|22652|10991|
|32|7|476131|453141|464900|453479|465225|22652|10906|
|32|8|476131|453141|464942|453479|465265|22652|10866|
|40|2|476131|459046|468846|459490|469158|16641|6973|
|40|3|476131|459046|471979|459490|472208|16641|3923|
|40|4|476131|459046|472859|459490|473104|16641|3027|
|40|5|476131|459046|473205|459490|473438|16641|2693|
|40|6|476131|459046|473459|459490|473682|16641|2449|
|40|7|476131|459046|473596|459490|473816|16641|2315|
|40|8|476131|459046|473645|459490|473859|16641|2272|
|46|2|476131|461193|473615|461743|473861|14388|2270|
|46|3|476131|461193|475779|461743|475828|14388|303|
|46|4|476131|461193|475984|461743|476009|14388|122|
|46|5|476131|461193|476061|461743|476078|14388|53|
|46|6|476131|461193|476097|461743|476107|14388|24|
|46|7|476131|461193|476110|461743|476119|14388|12|
|46|8|476131|461193|476114|461743|476120|14388|11|
|52|2|476131|462223|475232|462816|475391|13315|740|
|52|3|476131|462223|476128|462816|476130|13315|1|
|52|4|476131|462223|476131|462816|476131|13315|0|
|52|5|476131|462223|476131|462816|476131|13315|0|
|52|6|476131|462223|476131|462816|476131|13315|0|
|52|7|476131|462223|476131|462816|476131|13315|0|
|52|8|476131|462223|476131|462816|476131|13315|0|

El único caso abierto con margen al permitir hasta tres sitios en p=52 es 286196. Los tres abiertos sin margen también se resuelven al pasar a cuatro. La prueba de cuatro en todo el tramo nuevo no depende de sumar 100.

### Sólo la separación

En `abc_minimo_continuacion` se examinan las 128 longitudes de 276214 a 276341. Se compara exigir un solo sitio con permitir hasta ocho, variando p. Se cuenta como acierto exclusivamente la exclusión por K≤2^65536.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|65536|24|128|71|73|71|75|57|53|
|65536|32|128|71|75|71|81|57|47|
|65536|40|128|71|80|71|85|57|43|
|65536|46|128|71|83|71|89|57|39|
|65536|52|128|71|86|71|93|57|35|

Desde p=46 hasta 52 se excluyen cuatro longitudes más con el límite de ocho. A diferencia de la prueba de aproximación, en esta prueba todavía sirve aumentar el número admitido de sitios por palabra.

### Restos con alguna pregunta pendiente

En `abc_resto_continuacion` el índice es 2372 y el corte varía p. Un voto por resto módulo 2500. Para cubrirlo deben resolverse todas sus longitudes en la población de 476131. Se compara un solo sitio con hasta ocho, con margen.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2372|24|2500|0|0|0|0|2500|2500|
|2372|32|2500|0|0|0|0|2500|2500|
|2372|40|2500|0|0|0|698|2500|1802|
|2372|46|2500|0|0|0|2489|2500|11|
|2372|52|2500|0|2|0|2500|2500|0|

## Verificación y límites

El [control](control_continuaciones.py) agrupa las ternas que admiten una misma continuación por la altura de destino. Usa la paridad fijada por el salto y las dos alturas, y recupera los restos por inversión de T. El [contraste](verificar_continuaciones.py) extrae los predecesores de sitios enteros, calcula todos los conjuntos por estado y sólo al final une los que tienen el mismo bit. Representa cada rotación como un producto de dos mitades y suma distancias consecutivas en el círculo. El control utiliza productos sin signo de 64 bits conservando los P≤52 bits bajos, válidos por reducción módulo 2ᴾ. El contraste mantiene cada producto parcial por debajo de 2^55.

Los [testigos](testigos_continuaciones_20261214.jsonl) guardan l, zₗ, E(l) y los registros de cada P con tamaños de ambos conjuntos y las ocho distancias G. Son 6652 ventanas y 19855 pares de ventana y observación. Se recalculan tanto los datos de fase constante como todas las distancias. Los [votos de longitud](longitudes_continuaciones_20261214.jsonl) y [clases](clases_continuaciones_20261214.jsonl) se cotejan uno por uno. La [salida resumida](evidencia_continuaciones.txt) incluye el barrido sin cobertura heredada.

La siguiente consulta devuelve 286196. Cambiar a plazo 4 devuelve el conjunto vacío.

```sql
WITH RECURSIVE pos(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM pos WHERE i<3968)
SELECT primero+i-1 AS L FROM fase3longitudes JOIN pos ON i<=total
WHERE serie='abc_margen_continuacion' AND indice=52 AND plazo=3
  AND substr(codigos,i,1)='0';
```

Reproducción desde este directorio con Python 3, NumPy y la base generada. Se usó NumPy 2.5.5.

```sh
destino=$(mktemp -d)
python3 -B control_continuaciones.py --procesos 6 --salida "$destino" > "$destino/evidencia.txt"
cmp "$destino/evidencia.txt" evidencia_continuaciones.txt
for f in *_continuaciones_20261214.jsonl; do cmp "$f" "$destino/$f"; done
python3 -B verificar_continuaciones.py --procesos 5 --base ../../afirmaciones.db
```

[Continuaciones.lean](Continuaciones.lean) importa FaseConstante. Diez comprobaciones con `#print axioms` cubren la reserva, la distancia en altura baja, el paso de las paridades a (2) y (3), la inversión modular, la contradicción de separación en una lista prolongada, el rango de una etiqueta, la coincidencia desde un mismo sitio, el cambio de escala y la cota de r. La formalización es parcial. Quedan fuera de Lean la construcción de los conjuntos, la extracción del rango a partir de las distancias ordenadas, las cotas numéricas por longitud y el paso final a logaritmos.

## Siguiente contraste

En g=2371 la aproximación exigiría exponente 7629/2371. El cierre de 2372 no lo implica. Determinar primero qué longitudes quedarían sin cubrir, con la separación y el margen adecuados a la nueva escala. Después comparar las continuaciones agrupadas sólo por altura con las que conservan además el resto o la terna terminal.
