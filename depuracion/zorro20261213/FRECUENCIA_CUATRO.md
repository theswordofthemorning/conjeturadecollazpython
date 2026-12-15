# Gatas y Ratón · Frecuencia de las visitas de cuatro

14 de diciembre de 2026 · [Método](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Visitas intermedias](INTERMEDIAS.md) · [Transferencia](RETORNO_ESTRECHO.md) · [SQLite](VARIACIONES.md)

**En un solo origen importa también lo que pasa después de la primera visita de cuatro.** Si la primera visita de uno no se transfiere, una frecuencia alta de visitas de cuatro en un solo tramo largo impone una aproximación más estrecha entre potencias. El tramo puede estar al final del prefijo. La misma técnica da restricciones para una frecuencia muy baja, con otro exponente.

## Qué se exige a un fallo

T divide los pares por dos y toma (3x+1)/2 en impares, continuando tras 1. Fijar n entero positivo. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1) y pⱼ,qⱼ sus pesos de impares en [0,j). Exigir xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H. Sea i la primera fecha con T(u)=xᵢ para algún 0<u<n. Para j<i se cuenta una visita de cuatro si Tᵃu=xⱼ para algún 0<u<n, a≤min(4,j). Se cuenta **la fecha exacta** una sola vez. Todos los intervalos de fechas de esta ficha son semiabiertos.

Supóngase que falta [F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo), el certificado de la visita para todos los levantamientos del resto mínimo. Con r=n mod 2ⁱ, Xⱼ=Tʲr y L mínimo con r≤1024·2ᴸ ya se sabe

    i>2^65536,   n≥2ⁱ,   L≥275985,   512·2ᴸ<r,   Xⱼ≥r para 0≤j≤i.

Fijar un entero g entre 250 y 2374 y definir

    D=2^⌊gL/10000⌋,       α=10000/g−1.

Llamemos aproximación de exponente α a la existencia de enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α).                             (1)

Los logaritmos son naturales. Si i≤D se obtiene (1) directamente. Si i>D y **un solo** tramo [u,u+D)⊆[0,i) cumple la condición indicada, también se obtiene (1). V es el número de fechas de visita de cuatro en ese tramo.

| g | Condición suficiente sobre V/D | α |
|---:|---|---:|
| 250 | ≥106/1000 | 39 |
| 1000 | ≥3/32 | 9 |
| 1600 | ≥3/40 | 21/4 |
| 1900 | ≥1/16 | 81/19 |
| 2075 | =0 | 317/83 |
| 2250 | ≤46/10000 o ≥421/10000 | 31/9 |
| 2374 | ≤138/10000 o ≥297/10000 | 3813/1187 |

En particular, si falla la transferencia y no hay aproximación de exponente 31/9, se necesitan **más de 46 y menos de 421 visitas por cada 10000 fechas en promedio en todo tramo de longitud D para g=2250**. Se aplica a cada tramo de esa longitud, no a bloques de 10000 pasos. La longitud cambia con g. La [condición según la primera fecha h](RETORNO_ESTRECHO.md#cuánto-se-tendrían-que-acercar-las-potencias) sigue disponible aunque no se conozca V.

El [cálculo con todas las ventanas](PAREJAS_LOCALES.md#restricción-para-un-solo-tramo) estrecha los límites de g=2250 a 95/2<10000V/D<418 en las mismas condiciones y añade restricciones sobre los pares.

## Recuperar un sitio lejos del origen

Se necesitan dos propiedades ya probadas en [el retorno a la franja](RETORNO_ESTRECHO.md#consecuencia-para-la-transferencia). Para 21≤j<i se tiene Xⱼ≡xⱼ mod 81, y los primeros i bits de paridad del representante y del origen coinciden. Antes de i la pendiente Wⱼ=3^(pⱼ)/2ʲ supera 0,999999 desde 21, y llega a superar 1,5·0,999999 si xⱼ≡2 mod 3. Es menor que 17/2, o que 17/6 si qⱼ=pⱼ+1.

**Altura uniforme.** Se tiene Xⱼ≤9r para todo j<i. Hasta 256j≤r basta la [cota de coste](CostoEscala.lean), que da (3r−j)Xⱼ≤3r·Wⱼr, con Wⱼ≤17/2 desde cero. Si i>r/256, en el argumento de repetición anterior caben las N+1 ventanas de la población de uno. En efecto K₁≤2^⌊L/3⌋<r/256. Dos comienzos j<k≤r/256 cumplen Xⱼ=Xₖ. A partir de k se vuelve a recorrer dicha vuelta en el representante. Esto extiende la misma cota a todas las fechas restantes.

**Comparación relativa.** Elegir fechas j=21+v con un entero w tal que

    1≤3ʷ/2ᵛ<769/768.

En ellas Wⱼ es s=(3¹⁴/2²¹)·3ʷ/2ᵛ o su triple. Guardar el bit del triple, la terna (z,c,t) de [la codificación](RETORNO_ESTRECHO.md#contar-las-ventanas) y L bits de paridad izquierda. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ si z=0, o c=3^(z−1)yⱼ−xⱼ si z≥1.

Si dos ventanas dentro del mismo tramo tienen el mismo código, sean j y j+q sus comienzos distintos en orden. Entonces q<D, 256q≤r y

    768/769 ≤ W(j+q)/Wⱼ = 3^(p(j+q)−pⱼ)/2ᑫ ≤ 769/768.

En el segmento de Xⱼ a X(j+q) el suelo sigue siendo r. El [coste local](RepeticionLocal.lean) da, con U=W(j+q)/Wⱼ,

    U Xⱼ ≤ X(j+q),    (3r−q)X(j+q) ≤ 3r U Xⱼ,
    768 Xⱼ ≤ 769 X(j+q),    767 X(j+q) ≤ 769 Xⱼ.

La distancia es a lo sumo 2·9r/767<81·2ᴸ. Los sitios coinciden módulo 81 por t y módulo 2ᴸ por las paridades, luego son iguales. La condición de tamaño se exige ahora a la **distancia q**. Ambos comienzos pueden superar r/256.

**De la igualdad a (1).** Se aplican las [dos comparaciones del representante](CUPO_RESTO.md#dos-maneras-de-obtener-la-misma-desigualdad). Si i≤D tomar q=i−1 y a=pᵢ−1. En caso de repetición tomar q como arriba y a el peso de la vuelta. En ambos casos q+1≤D, 3ᵃ<2ᑫ y

    9r≤2(q+1)(G+1) si (G+1)3ᵃ≤G·2ᑫ, para cada entero G positivo.

Como D≤2^⌊L/3⌋, la [separación finita](RETORNO_ESTRECHO.md#separación-de-potencias) excluye q≤2^65536 usando G=2²⁶q. Para λ=q log 2−a log 3 se puede tomar G=⌈1/λ⌉. De (q+1)^(1+α)≤2ᴸ se deduce 2+1/λ>2304(q+1)^α, que implica (1).

## Sumas ponderadas

Para un código de longitud l, contar las visitas en [j,j+l) y filtrar la legalidad también en j+l<i. Denotar ese número por v. Para cada entero d de la tabla se asigna al código el **máximo** de 2^(d v) sobre sus realizaciones con la fase inicial exigida. Se suma por códigos distintos y se obtiene Z_d(l). El caso ∅ da peso uno si hay alguna realización sin visitas, cero en otro caso. Las sumas miden multiplicidades de palabras admisibles. No se supone una ley aleatoria de orígenes.

### Cómo acotar la suma

Se empieza en la franja de anchura relativa 1/768. Con m=768 y e igual al bit del triple más el peso izquierdo en k pasos, el posible W en j+k está en

    [A,B) = [3^(14+e)/2^(21+k), (m+1)·3^(14+e)/(m·2^(21+k))).

Se propagan las 190 ternas anteriores a uno con los mismos [filtros de extremos](RETORNO_ESTRECHO.md#contar-las-ventanas). En cada paso se permite una fase distinta dentro del intervalo. De los dos exponentes que pueden quedar, sólo el bajo admite visita de cuatro, pues el extremo inferior del alto es mayor que 17/6. Para el bajo, tras los filtros, se distingue lo siguiente.

* **Visita posible en el recuento** si t∈{20,47} y A<27/16. Es condición necesaria por [la visita puntual](VisitaIntermedia.lean), ya que W≤x/n. Al tener t≡2 módulo 3 también se exige B>1,5·0,999999.
* **Visita segura** si además B≤(27/16)·0,999999. En efecto W≥(1−(j+k)/(3n))x/n y (j+k)/(3n)<10⁻⁶. Así 16x<27n y sirve la inversa de cuatro. La fecha 21 queda fuera de la banda.

Para d>0 se multiplica por 2ᵈ en cada posible. Para d<0 se multiplica por 2ᵈ sólo en las seguras. Para ∅ se descarta la palabra al aparecer una segura. Esto da cotas superiores C_d(l) para Z_d(l). El último filtro de la ventana no añade peso. En el cálculo con d<0 se guarda un denominador común, potencia de dos, pasando el factor compensatorio a las ramas sin visita segura.

Para volver a la franja, desde fase y=3ʷ/2ᵛ se baja si el resultado es al menos 1 y se sube en caso contrario. En ambas filas el factor de bajada ℓ y el de subida U cumplen ℓ<1<U y U/ℓ<769/768. La pareja de cada casilla indica pasos y peso.

| Uso | Bajar | Subir |
|---|---|---|
| Elegir inicios | (485,306) | (1054,665) |
| Partir el código | (24727,15601) | (25781,16266) |

La [evidencia entera](evidencia_frecuencia_cuatro.txt) certifica para 0≤l≤25781 que C_d(l)≤2^(⌊R_d l/10000⌋+20). En cada corte c de la segunda fila se tiene 2C_d(c)≤2^⌊R_d c/10000⌋. R_d es el menor entero que sirve simultáneamente para estos dos cortes en el cálculo relajado.

| d | ∅ | −5 | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 | 6 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| R_d | 2072 | 2082 | 2112 | 2153 | 2232 | 2385 | 2666 | 3131 | 3801 | 4638 | 6575 | 8648 |

Para l mayor, elegir una realización de peso máximo por código. Se parte al volver a la franja con la segunda fila. Las paridades concatenadas, la terna y el bit del primer bloque recuperan el código. El producto de los pesos máximos de los dos bloques domina el peso conjunto porque sus intervalos de visitas son disjuntos. Luego

    Z_d(l) ≤ Z_d(24727) Z_d(l−24727) + Z_d(25781) Z_d(l−25781).

Cada sumando ocupa a lo sumo la mitad de la cota por inducción. Así Z_d(l)≤2^(⌊R_d l/10000⌋+20) para toda l. Se usa la recurrencia en los códigos con realización. No se presupone que C_d tenga esa propiedad.

## De las ventanas al tramo completo

Fijar I=[u,u+D)⊆[0,i) y suponer que no se da (1). Entonces entre los comienzos elegidos dentro de I los códigos de longitud L son todos distintos. Para d≠0 tomar

    ρ = (R_d+3−g)/(10000d).

Se usa sólo 0≤ρ≤1. Llamar excepcionales a las ventanas con v≥ρL si d>0, o v≤ρL si d<0. Cada una añade al menos 2^((R_d+3−g)L/10000) a Z_d(L). Por tanto su cantidad N cumple

    N ≤ 2^(⌊(g−3)L/10000⌋+20),      100000·(N+3)L < D.                    (2)

Para justificar el piso cuando ρL es fraccionario, dv es entero y alcanza al menos el techo de (R_d+3−g)L/10000. Para la segunda desigualdad poner p=⌊3L/10000⌋−21. Se tiene 2ᵖN≤D y 2ᵖ≤D. Para L≥275985 resulta p≥61 y 10⁶L<2ᵖ, usando 2ᵖ=2⁴⁹·2^(p−49)>2⁴⁹(p−49). El caso ∅ da (2) para ventanas sin visitas cuando g≥2075.

La primera fila de saltos asegura un inicio en [a,a+1054) para cualquier a≥21. Esto permite usar la frecuencia del tramo completo aun cuando se desconozca la posición de las visitas.

* **Muchas visitas.** Desde u+21+1054 tomar M=⌊(D−21−2108)/(L−1054)⌋ bloques consecutivos de longitud L−1054. Para cada comienzo b elegir una ventana que empiece en [b−1054,b). Contiene su bloque y acaba estrictamente antes de u+D. Los comienzos son distintos. Se dejan fuera menos de 2L fechas. Así V≤ρML+(N+2)L. Con M(L−1054)≤D y L/(L−1054)≤251/250 resulta V/D < 251ρ/250+1/100000.
* **Pocas visitas.** Desde u+21 tomar M=⌊(D−21)/(L+1054)⌋ bloques de longitud L+1054. En cada uno elegir un comienzo en sus primeras 1054 fechas. La ventana queda contenida con su último filtro. Son disjuntas, luego V≥ρ(M−N)L. Como D≤M(L+1054)+2L y L/(L+1054)≥249/250, sale V/D > 249ρ/250−1/100000. Para ∅ y g≥2075 no pueden estar todas las ventanas vacías, pues entonces M≤N contradice (2).

Estas desigualdades estrictas dan la tabla inicial por contraposición. Por ejemplo en g=1900 con d=2 se obtiene ρ=1234/20000 y V/D<38723/625000<1/16. En g=2250 con d=−2 y 1 se obtiene 5839/1250000<V/D<52597/1250000.

## Tablas A/B/C/D de Fase 3

A y B cuentan la primera regla en el corte inicial y en el nuevo. C y D cuentan la unión en esos cortes. Aquí D es la columna de la tabla. Las últimas columnas son N−C y N−D. El [lote](frecuencia_cuatro_20261214.jsonl) guarda cada voto en `fase3variaciones` con sus clases. La vista `fase3abcd` da los 182 cruces. Las tablas siguientes muestran los 28 cruces de patrones y una selección de las otras tres series.

### Tramos en los patrones ya conocidos

En `abc_tramo_cuatro`, primera visita de cuatro en 85 y última antes de uno en b. El índice es b. Se toman de [la base](../../afirmaciones.db) todas las máscaras interiores de `abc_patrones_cuatro` en plazo 57. Cada máscara recibe un voto, con las visitas de ambos extremos incluidas, y mantiene todas sus fechas al mover el corte. Para t=b−84−corte, la regla inicial pide al menos t/16 visitas en [85,85+t). La ampliada permite **cualquier tramo de t fechas** dentro de [85,b+1). El corte inicial es cero. Se observan sobre todo los dos lados del cambio en el número de visitas exigidas.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|134|1|16|11|5|11|5|5|11|
|134|2|16|11|11|11|11|5|5|
|134|17|16|11|8|11|10|5|6|
|134|18|16|11|14|11|15|5|1|
|180|1|512|382|256|382|256|130|256|
|180|15|512|382|186|382|221|130|291|
|180|16|512|382|326|382|361|130|151|
|180|31|512|382|176|382|255|130|257|
|180|32|512|382|336|382|413|130|99|
|180|47|512|382|160|382|347|130|165|
|180|48|512|382|352|382|482|130|30|
|180|63|512|382|256|382|427|130|85|
|180|64|512|382|448|382|508|130|4|
|218|1|8192|4096|2380|4096|2380|4096|5812|
|218|5|8192|4096|2380|4096|2380|4096|5812|
|218|6|8192|4096|4096|4096|4096|4096|4096|
|218|21|8192|4096|2248|4096|3004|4096|5188|
|218|22|8192|4096|4096|4096|4936|4096|3256|
|218|37|8192|4096|3088|4096|4075|4096|4117|
|218|38|8192|4096|5104|4096|6077|4096|2115|
|218|53|8192|4096|2976|4096|4569|4096|3623|
|218|54|8192|4096|5216|4096|6720|4096|1472|
|218|69|8192|4096|2816|4096|5162|4096|3030|
|218|70|8192|4096|5376|4096|7399|4096|793|
|218|85|8192|4096|2560|4096|6294|4096|1898|
|218|86|8192|4096|5632|4096|7950|4096|242|
|218|101|8192|4096|4096|4096|7459|4096|733|
|218|102|8192|4096|7168|4096|8178|4096|14|

En b=218 hay trece posiciones interiores. Con t=134 se necesitan nueve visitas contando ambos extremos. Cumple la mitad de las 8192 máscaras. Al pasar a 133 sigue haciendo falta la novena visita pero se pierde al menos uno de los extremos. De las siete o más interiores iniciales se pasa a ocho o más. Salen exactamente C(13,7)=1716. Con t=128 bastan ocho en total y vuelven las 1716, pues desde 85 aún caben todas las interiores. Con t=64 se gana al desplazar el comienzo en 7399−5376=2023 casos. Estas preguntas miden la frecuencia en calendarios físicos cortos. Su longitud no alcanza la del resultado condicional anterior.

**Las catorce máscaras restantes en 32.** En un calendario de [saltos de ocho y once](INTERMEDIAS.md#la-inversa-y-el-calendario) nunca se encadenan dos de once, pues la fase de llegada del primero supera 128/81. Tres saltos suman a lo sumo 30 y cuatro suman al menos 32. Dos visitas caben en un mismo tramo de 32 fechas exactamente cuando distan a lo sumo tres saltos. Todo intervalo entre dos fechas que distan menos de 32 se puede completar dentro de la población si b−84≥32.

Si hay r₀ saltos entre las visitas de los extremos, una máscara que no cubre la pregunta descompone r₀ en a partes de al menos cuatro, una por separación consecutiva. Al quitar tres a cada parte se cuentan composiciones positivas. El número pendiente es

    suma de C(r₀−3a−1,a−1) para 1≤a≤⌊r₀/4⌋.

Para r₀=5,10,14 da 1,4,14. En el último caso las contribuciones son 1+7+6. Vale para cualquier lista de candidatas con extremos obligatorios bajo la ley de máscaras de [visitas intermedias](INTERMEDIAS.md#la-regla-completa).

### Cómo se reparten las 793 pendientes en 64 fechas

Con b=218 se puede mantener fijo el número de visitas y comparar sólo su orden. El corte 70 deja 134−70=64 fechas. La [base](../../afirmaciones.db) incluye los dos extremos de forma implícita, de ahí el 2 inicial.

```sql
WITH RECURSIVE unos(x,k,f,c) AS (
    SELECT CAST(resto AS INTEGER),2,formula,copa FROM fase3clases
    WHERE serie='abc_tramo_cuatro' AND indice=218 AND plazo=70
    UNION ALL
    SELECT x/2,k+(x&1),f,c FROM unos WHERE x>0
)
SELECT k AS visitas, count(*) AS patrones, sum(f) AS desde_85,
       sum(c) AS algun_inicio, sum(1-c) AS pendientes
FROM unos WHERE x=0 GROUP BY k ORDER BY k
```

Con dos, tres, cuatro, cinco, seis y siete visitas quedan respectivamente 1, 13, 78, 246, 350 y 105 máscaras. Suman 793. A partir de ocho visitas se cubren todas. Con siete hay 1287 máscaras, de las que 531 cumplen desde 85 y otras 651 al desplazar el tramo.

**Comprobación de los 105 casos.** Numerar las candidatas de 0 a 14. Dos de ellas distan menos de 64 pasos exactamente cuando sus índices distan a lo sumo seis. Para s saltos con h de once pasos la razón entre las fases es 3^(5s+2h)/2^(8s+3h) y debe caer en (8/9,9/8). Al probar 0≤h≤s≤7 se llega a 54 o 57 pasos con seis saltos y a 65 o 68 con siete. Para s≥8 bastan los 8s pasos mínimos.

Por tanto, si no caben cuatro visitas en 64 fechas, cada visita y la tercera posterior distan al menos siete índices. Con siete visitas la cuarta debe estar a siete o más de ambos extremos. Su índice queda fijado en 7 y una octava visita sería imposible. La lista completa queda

    0, a, b, 7, 7+c, 7+d, 14
    1≤a<b≤6,   1≤c<d≤6,   a≤c,   b≤d.

Para cada c,d se suman d−a elecciones de b entre a=1 y c. La suma de c(d−1)−c(c−1)/2 sobre 1≤c<d≤6 da 105. [Lean](DensidadLocal.lean) verifica la prueba finita de los saltos y las desigualdades de índices, y vuelve a contar las cuádruplas con el núcleo.

La [clasificación por orden](ORDEN_CUATRO.md#el-máximo-que-aún-deja-una-pregunta) explica por qué las 105 siguen pendientes en 65 fechas y entran en 66. El reparto del número de pares se obtiene para cualquier número de bloques.

### Presupuesto de una ventana

En `abc_ventana_cuatro` el índice l es la longitud y el corte g empieza en 250. Un voto por umbral entero k desde cero hasta el número de fechas en que el intervalo de pendiente bajo admite la banda de visita. Se pregunta si cabe en 2^⌊g l/10000⌋ la cota para **alguno** de los dos conjuntos de palabras, con al menos k visitas o con a lo sumo k. Se usa C_d(l)·2^(−d k) con d positivo para el primero y negativo para el segundo. La regla inicial usa d=±1. La ampliada permite todos los d no nulos de la tabla y ∅ para k=0. No se presupone que cada k sea realizable.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|1900|56|0|4|1|20|55|36|
|512|2250|56|0|22|1|28|55|28|
|512|2374|56|0|28|1|32|55|24|
|4096|1900|443|0|118|12|186|431|257|
|4096|2250|443|0|261|12|276|431|167|
|4096|2374|443|0|357|12|357|431|86|
|8192|1900|887|0|251|26|379|861|508|
|8192|2250|887|0|543|26|573|861|314|
|8192|2374|887|0|745|26|745|861|142|
|24727|1900|2681|0|789|85|1160|2596|1521|
|24727|2250|2681|0|1700|85|1776|2596|905|
|24727|2374|2681|0|2314|85|2314|2596|367|
|25781|359|2795|0|0|89|124|2706|2671|
|25781|500|2795|0|0|89|185|2706|2610|
|25781|767|2795|0|0|89|300|2706|2495|
|25781|1000|2795|0|0|89|450|2706|2345|
|25781|1293|2795|0|0|89|640|2706|2155|
|25781|1600|2795|0|48|89|904|2706|1891|
|25781|1800|2795|0|564|89|1080|2706|1715|
|25781|1900|2795|0|822|89|1209|2706|1586|
|25781|1904|2795|0|832|89|1214|2706|1581|
|25781|2000|2795|0|1080|89|1338|2706|1457|
|25781|2074|2795|0|1270|89|1434|2706|1361|
|25781|2075|2795|0|1273|89|1436|2706|1359|
|25781|2100|2795|0|1338|89|1478|2706|1317|
|25781|2160|2795|0|1492|89|1586|2706|1209|
|25781|2200|2795|0|1595|89|1673|2706|1122|
|25781|2204|2795|0|1606|89|1686|2706|1109|
|25781|2238|2795|0|1710|89|1804|2706|991|
|25781|2250|2795|0|1772|89|1851|2706|944|
|25781|2300|2795|0|2030|89|2044|2706|751|
|25781|2314|2795|0|2102|89|2102|2706|693|
|25781|2350|2795|0|2288|89|2288|2706|507|
|25781|2374|2795|0|2412|89|2412|2706|383|

### Umbrales de pocas visitas

En `abc_pocas_cuatro` se pregunta si la sola hipótesis V/D≤b/10000 fuerza (1) dado el fallo. El índice 150 es el máximo b, con un voto por entero desde cero. El corte g arranca en 250. Se compara d=−1 con el mejor de los negativos y, para b=0, el caso ∅. En g=2250 se cubren 0,…,46 frente a 0,…,14 con la regla inicial.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|150|1000|151|0|0|0|0|151|151|
|150|1900|151|0|0|0|0|151|151|
|150|2074|151|0|0|0|0|151|151|
|150|2075|151|0|0|0|1|151|150|
|150|2100|151|0|0|0|3|151|148|
|150|2160|151|0|0|0|15|151|136|
|150|2200|151|0|0|0|29|151|122|
|150|2204|151|0|0|0|30|151|121|
|150|2238|151|0|3|0|41|151|110|
|150|2250|151|0|15|0|47|151|104|
|150|2300|151|0|65|0|72|151|79|
|150|2314|151|0|79|0|79|151|72|
|150|2350|151|0|115|0|115|151|36|
|150|2374|151|0|139|0|139|151|12|

### Umbrales de muchas visitas

En `abc_muchas_cuatro` la hipótesis pasa a V/D≥b/10000. Se usa b de 0 a 1072 y se compara d=1 con todos los positivos. En g=1900 se certifican los umbrales desde 620 frente a 773 con la regla inicial. Al aumentar g disminuye la exigencia de aproximación y aumenta la longitud del tramo. Los votos son umbrales fijos, sin identificar los tramos de distintas longitudes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1072|359|1073|0|0|18|32|1055|1041|
|1072|500|1073|0|0|18|55|1055|1018|
|1072|767|1073|0|0|18|100|1055|973|
|1072|1000|1073|0|0|18|159|1055|914|
|1072|1293|1073|0|0|18|232|1055|841|
|1072|1600|1073|0|0|18|335|1055|738|
|1072|1800|1073|0|200|18|403|1055|670|
|1072|1900|1073|0|300|18|453|1055|620|
|1072|1904|1073|0|304|18|455|1055|618|
|1072|2000|1073|0|401|18|503|1055|570|
|1072|2074|1073|0|475|18|540|1055|533|
|1072|2075|1073|0|476|18|541|1055|532|
|1072|2100|1073|0|501|18|553|1055|520|
|1072|2160|1073|0|561|18|583|1055|490|
|1072|2200|1073|0|602|18|604|1055|469|
|1072|2204|1073|0|606|18|606|1055|467|
|1072|2238|1073|0|640|18|640|1055|433|
|1072|2250|1073|0|652|18|652|1055|421|
|1072|2300|1073|0|702|18|702|1055|371|
|1072|2314|1073|0|716|18|716|1055|357|
|1072|2350|1073|0|752|18|752|1055|321|
|1072|2374|1073|0|776|18|776|1055|297|

## Verificación y límites

* [Control](control_frecuencia_cuatro.py) consulta las 8720 máscaras iniciales, cuenta con extremos de visitas y avanza por hijos de cada terna. [Segundo programa](verificar_frecuencia_cuatro.py) reconstruye las candidatas y prueba cada desplazamiento por sumas de prefijos. Cuenta por predecesores físicos y contrasta cada cota con potencias enteras. Los doce pares de recuentos se cotejan mediante SHA-256 sobre 309384 sumas. Se codifican el exponente del denominador y el largo binario del numerador con dos bytes cada uno, seguidos del numerador en bytes mínimos, todo de mayor a menor peso.
* [RepeticionLocal](RepeticionLocal.lean) prueba el coste desde cualquier sitio, la recuperación por congruencias y la extensión del techo tras una repetición. [PesoLocal](PesoLocal.lean) prueba los retornos, la espera de menos de 1054 y la inducción sobre las sumas. [DensidadLocal](DensidadLocal.lean) verifica el error de (2) y ambas conversiones de frecuencia bajo las desigualdades de los bloques. [BrechaLocal](BrechaLocal.lean) deduce la condición entera sobre q y las dos especializaciones en g=1900 y 2250. Lean 4.32.2, `#print axioms` sin `sorryAx`.
* Son pruebas escritas la interpretación de los recuentos, la elección de las ventanas y su enlace con las hipótesis de Lean, las composiciones y la deducción logarítmica. Los cálculos finitos son reproducibles. Queda abierta la transferencia universal. Una frecuencia en el intervalo permitido no demuestra la existencia de un fallo.

Para cotejar con SQLite desde esta carpeta se ejecuta

```sh
python3 -B control_frecuencia_cuatro.py
python3 -B verificar_frecuencia_cuatro.py
```

La opción `--lote` del segundo control permite verificar los votos antes de regenerar la base.
