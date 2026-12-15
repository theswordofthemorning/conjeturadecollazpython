# Gatas y Ratón · El orden de las visitas a frecuencia fija

14 de diciembre de 2026 · [Método de Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Visitas intermedias](INTERMEDIAS.md) · [Frecuencia](FRECUENCIA_CUATRO.md) · [SQLite](VARIACIONES.md)

**Con siete visitas en el calendario de 85 a 218 hay 105 patrones sin cuatro visitas en 64 fechas. Los 105 siguen fuera en 65 y entran en 66.** El salto se mantiene al ampliar el calendario en bloques completos de siete saltos y fijar el máximo de visitas compatible con la pregunta pendiente. Además se explica el reparto 6, 24, 45, 24, 6 de esos 105 patrones según su número de pares consecutivos.

## Población y pregunta

T divide los pares por dos y lleva los impares a (3x+1)/2, continuando tras 1. Para n positivo, xⱼ=Tʲn, yⱼ=Tʲ(n+1), con pesos de entradas impares en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H y fusión con pesos iguales en H. Antes de la primera visita de uno, fecha i con T(u)=xᵢ para algún 0<u<n, se marca la fecha j si llega a xⱼ algún 0<u<n en a lo sumo min(j,4) pasos. Una fecha cuenta una vez.

Usamos la [ley de máscaras de las visitas intermedias](INTERMEDIAS.md#la-regla-completa). La primera y la última visitas de cuatro anteriores a i son obligatorias. La primera tiene fase en (3/2,12393/8192) y cada candidata tiene fase 3ᵖ/2ʲ en (3/2,27/16). Se consideran todas las elecciones interiores, con el mismo peso por máscara. Se permite variar el origen, i y H. Para fechas posteriores a 1617915882 la identificación completa con el calendario se usa para realizaciones con orígenes arbitrariamente grandes. Los resultados combinatorios se refieren al calendario definido por las fases.

Sean T₀,…,Tᵣ las fechas candidatas en orden. El subíndice cuenta **saltos entre candidatas**. Se pregunta si existe un tramo de t fechas consecutivas dentro de [T₀,Tᵣ+1) que contenga al menos u+1 visitas. Se supone t≤Tᵣ−T₀+1. Si f₀=0<…<fₙ=r son los índices elegidos, la respuesta es negativa exactamente cuando

    T_{f(j+u)}−T_{fⱼ} ≥ t    para todo 0≤j≤n−u.                             (1)

Una distancia menor que t permite extender el intervalo de las visitas hasta t fechas sin salir del calendario. En las series de 64 fechas y sus variaciones se mantienen **cuatro visitas** como objetivo al mover t.

## De las fechas a los índices

Cada salto de ocho añade cinco impares y cada uno de once añade siete. Para d saltos de los que b son de once, la longitud es 8d+3b, el peso 5d+2b y se requiere

    8/9 < 3^(5d+2b)/2^(8d+3b) < 9/8.

Al recorrer 0≤b≤d las únicas longitudes que pasan son las siguientes.

| d | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|
| Longitudes | 27,30 | 35,38 | 46,49 | 54,57 | 65,68 | 73,76 | 81,84 | 92,95 | 100,103 | 130,133 |

Si la longitud máxima para s−1 saltos es menor que t y la mínima para s es al menos t, (1) equivale a

    f(j+u) ≥ fⱼ+s.                                                          (2)

Basta comparar los dos extremos porque las fechas son crecientes. Para cuatro visitas, u=3 y s=7 funcionan desde t=58 hasta 65. Otros ejemplos con u+1=⌈t/16⌉ son (u,s,t)=(2,5,40), (3,6,50), (4,9,80) y (5,11,96). En las longitudes que cruzan una de las parejas de la tabla se conserva (1).

### El máximo que aún deja una pregunta

Tomar r=ms con m≥1 y 2≤u<s. De (2) se sigue f(j+ku)≥fⱼ+ks. Por tanto n≤mu. Con n=mu las dos desigualdades desde los extremos obligan a

    fₖᵤ=ks    para k=0,…,m.

Entre ks y (k+1)s hay que escoger p=u−1 posiciones de 1,…,S con S=s−1. En bloques sucesivos cada posición, comparada con la de igual rango, sólo puede quedarse o aumentar. Esta condición equivale a (2). Repetir cualquier columna creciente da un testigo, así que el máximo exacto es **mu+1 visitas**. A partir de aquí llamamos extremas a las máscaras pendientes con ese total.

**El salto de 65 a 66.** Para u=3, s=7 y m≥2 todas las extremas evitan cuatro visitas en 65 fechas. Las candidatas de índices 0,7,14 están elegidas. Si las dos separaciones fueran de 68, los catorce saltos sumarían 136, por encima de 133. Al menos una separación es de 65 y contiene cuatro visitas en 66 fechas contando ambos extremos. Así 66 es la primera longitud que garantiza cuatro visitas para toda máscara con 3m+1 visitas. Con m=1 la primera separación puede ser de 68, como de 85 a 153, y entonces hacen falta 69 fechas. [OrdenCalendario](OrdenCalendario.lean) comprueba el argumento discreto bajo las condiciones del calendario.

## Dos maneras de contar las mismas máscaras

Un par es una pareja de visitas en candidatas consecutivas. Se cuenta cada enlace, de modo que tres consecutivas aportan dos pares. Escribir cada bloque como 0<a₁<…<aₚ<s y añadir a₀=0, aᵤ=s.

* En el primer recuento se suman por separado los pares de cada rango, o sea las veces que aᵢ₊₁=aᵢ+1 para i=0,…,u−1. A continuación se anota para cada nivel interior k=1,…,s−u−1 el número de bloques en que algún aᵢ−i vale k, una vez por bloque. En total hay S contadores.
* En el segundo se anota cuántos bloques ocupan cada posición de 1 a S.

**Ambos vectores tienen la misma distribución conjunta y ésta se conserva bajo cualquier permutación de sus S coordenadas.** En particular el número P de pares tiene la misma distribución que Q, el número de visitas interiores en cualquier conjunto fijo de u posiciones repetido en todos los bloques. P y Q pueden diferir en la misma máscara.

### Demostración por columnas

Poner las m columnas de p posiciones en orden. Las filas son débiles y las columnas estrictas. Al restar i en la fila i se obtiene una matriz débil en ambas direcciones con entradas entre 0 y s−u. La operación es reversible. En cada columna, el nivel 0 presente indica el primer par y el nivel s−u presente indica el último. Una igualdad entre filas contiguas indica un par interior. Los demás niveles se cuentan una vez por columna en que aparecen.

Esta es una aplicación rectangular de la [identidad de Jacobi–Trudi refinada, teorema 1.2 en Jang Soo Kim](https://arxiv.org/pdf/2008.12000#page=2). La identidad combinatoria es previa. Aquí se usa para los saltos y los pares de visitas. Se da también la deducción siguiente, que permite cotejar el recuento sin presuponer la identidad.

Dar una variable por nivel en la lista X y una variable zᵢ por igualdad vertical entre filas i e i+1. Un nivel presente en una columna aporta su variable una sola vez. Escribir hₖ(Y) para el coeficiente de tᵏ en el producto de (1−yt)⁻¹ para y de la lista Y, con hₖ=0 si k<0. Para una forma de filas izquierdas λ₁≥…≥λₚ≥0 el polinomio de matrices débiles es

    det [ h_(λᵢ−i+j)(X,z₁,…,zᵢ₋₁) ]    1≤i,j≤p.                         (3)

**Prueba de (3).** Con X vacío, la primera fila del determinante se anula si λ₁>0 y la matriz es triangular de diagonal uno para la forma vacía. Añadir al final de X el nivel mayor de variable x. Las casillas anteriores forman una figura μ contenida en λ. Con λₚ₊₁=0, en la fila i el factor de las nuevas casillas es

    x^(λᵢ−max(λᵢ₊₁,μᵢ)) zᵢ^max(λᵢ₊₁−μᵢ,0).

Se cobra x en la última aparición de la columna y zᵢ donde la nueva casilla tiene debajo el mismo nivel. En la última fila se puede usar zₚ=0 con exponente cero.

Sea Rᵢ(b) la fila i de (3) con λᵢ=b antes de añadir x. En la expansión por multilinealidad sumar independientemente sobre b≤λᵢ, incluso negativos. Sólo hay un número finito de filas no nulas. Se pueden descartar los b negativos en la última fila. De abajo arriba, fijada μᵢ₊₁=c, la suma de las filas infractoras b<c es

    x^(λᵢ−λᵢ₊₁) zᵢ^(λᵢ₊₁−c+1) Rᵢ₊₁(c).

Sale de sumar la serie geométrica en zᵢ. El determinante se anula por filas proporcionales. Quedan exactamente las figuras μ, y por inducción la suma buscada. Por otro lado, si R′ denota las filas con x añadido, la suma independiente de la fila i es

    R′ᵢ(λᵢ) + (zᵢ−x)x^(λᵢ−λᵢ₊₁) R′ᵢ₊₁(λᵢ₊₁).

Se obtiene separando b<λᵢ₊₁ y usando zᵏ−xᵏ=(z−x)∑ zᵃx^(k−1−a), 0≤a<k. El segundo término se omite para i=p. La transformación de filas es triangular de diagonal uno, lo que prueba (3).

En el rectángulo λᵢ=m, se puede completar el alfabeto de cada fila hasta Y=(X,z₁,…,zₚ₋₁) sin cambiar el determinante. Sumar a la fila i la siguiente multiplicada por zᵢ incorpora zᵢ, por hₖ(U,z)=hₖ(U)+z hₖ₋₁(U,z). Hacer una pasada de arriba abajo y repetir sobre las filas que todavía carecen de variables, empleando cada vez la primera que les falta. Se llega a

    det [ h_(m−i+j)(Y) ].                                                 (4)

Y tiene s−u+1+p−1=S variables. La expresión es simétrica en todas ellas. Aplicando (3) con niveles Y e igualdades verticales de peso cero se cuentan las matrices de columnas estrictas y entradas de 1 a S por sus ocupaciones. Su determinante también es (4). La igualdad de coeficientes prueba la afirmación.

## Qué cambia en el reparto de pares

Como las S coordenadas suman mp, la media de P es mpu/S. Su distribución es simétrica bajo P↦mp−P si y sólo si s=2u+1. En efecto esa simetría exige media mp/2, y cuando S=2u basta intercambiar las u posiciones marcadas y su complemento. Por ejemplo, mantener u=3 y cambiar de s=7 a s=6 rompe la simetría. La media pasa de m a 6m/5.

### Recuento exacto para cuatro en 64

Tomar s=7 y u=3. Son dos filas débiles con columnas estrictas y seis posiciones. Para dos filas de longitudes a≥b≥0 sobre d letras, (3) con igualdades prohibidas da

    B_d(a,b) = C(a+d−1,d−1) C(b+d−1,d−1)
             − C(a+d,d−1) C(b+d−2,d−1),

donde C es el coeficiente binomial y un índice superior menor que el inferior da cero. El número de máscaras extremas es

    N_m = B₆(m,m) = 5 C(m+5,5)² / ((m+1)(m+5)).

La distribución de P coincide con la ocupación de las posiciones 1,2,3. Las entradas en estas posiciones forman dos filas iniciales de longitudes a,b. Tras girar media vuelta el complemento e invertir el orden de las letras, quedan filas de longitudes m−b y m−a. Para P=k se cuentan

    ∑ B₃(a,b) B₃(m−b,m−a)      con a+b=k, 0≤b≤a≤m,                      (5)
    B₃(a,b) = (a−b+1)(a+2)(b+1)/2.

Con m=2, N₂=105 y las cantidades para k de 0 a 4 son 6,24,45,24,6. Esas 105 máscaras son exactamente las de [siete visitas pendientes](FRECUENCIA_CUATRO.md#cómo-se-reparten-las-793-pendientes-en-64-fechas) en la base.

Para obtener la varianza, una posición aparece j veces en B₅(m,m−j) máscaras. Se puede tomar la última posición por simetría y quitar las j letras finales de la fila baja. El número es proporcional a (j+1)C(m−j+3,3). El factor de normalización de esos pesos es C(m+5,5) por el coeficiente de grado m en (1−x)⁻²(1−x)⁻⁴. Derivando el primer factor una y dos veces y compensando con x y x² se obtienen E[j]=m/3 y E[j(j−1)]=m(m−1)/7. Cada contador tiene varianza 2m(m+6)/63 y dos distintos tienen covarianza igual a menos un quinto de ella, pues la suma de los seis es fija. P suma tres contadores. Por tanto

    E[P]=m,       Var(P)=2m(m+6)/35.

### Qué ocurre al crecer el calendario

Fijar 3m+1 visitas en 7m saltos con extremos elegidos. La proporción se mide sobre las 3m separaciones entre visitas sucesivas. Se comparan dos leyes uniformes.

* **Sin filtrar por el tramo.** Las 3m separaciones positivas suman 7m. Para P=k hay C(3m,k)C(4m−1,3m−1−k) elecciones. Se escogen los k unos y se reparte el resto en partes de al menos dos. Equivale a contar aciertos al elegir 3m−1 elementos de 7m−1, con 3m marcados. La media de P/(3m) es (3m−1)/(7m−1) y su varianza es (3m−1)(4m−1)4m / (3m(7m−1)²(7m−2)). Se deduce contando cada posición marcada y cada par de ellas. La proporción se concentra en 3/7.
* **Con la condición de no tener cuatro en 64.** La media de P/(3m) es 1/3 y la varianza tiende a **2/315**. Por estar acotada la proporción, no puede converger en probabilidad a una constante. La condición conserva una dispersión positiva incluso en calendarios muy largos.

Hay una ley límite explícita en la segunda población. Para X=P/m, la densidad es simétrica respecto de 1, vale cero fuera de [0,2] y en 0≤x≤1 es

    f(x)=12x⁵(1−x)+(12/7)x⁷,     F(x)=x⁶(28−24x+3x²)/14.

Para comprobarlo poner x=k/m≤1 y t=b/m en (5). Cada sumando dividido por m⁶ vale (x−2t)²(x−t)t(1−t)(1−x+t)/4 con error O(1/m) uniforme, por expansión de los factores. Como N_m/m⁸ tiende a 1/2880, m por la probabilidad de k tiende a la integral de ese producto sin el 1/4, multiplicada por 720, entre 0 y x/2. La aproximación por sumas de Riemann es uniforme porque el integrando y su derivada en t están acotados en el triángulo. Sustituir t=xv da integrales de (1−2v)²[v(1−v)]ʲ entre 0 y 1/2 que valen 1/60 y 1/420 para j=1,2. Sale f y, por otra suma de Riemann, su integral F. La simetría completa el intervalo.

La fracción límite con |P/(3m)−1/3|≤r/1000 es 1−2F(1−3r/1000) para 0≤r≤333. Los primeros radios enteros que alcanzan el 50 %, 90 % y 95 % son respectivamente **54, 133 y 158 milésimas**. Las desigualdades a ambos lados son estrictas. Por tanto esos radios se estabilizan para m suficientemente grande. No se fija aquí desde qué m.

## Cuándo se complementan las dos reglas

Con s=7, u=3 y un conjunto E de tres posiciones entre 1 y 6, comparar P≤k y Q≤k, donde Q cuenta las ocupaciones de E en los m bloques. Las dos reglas cubren el mismo número de máscaras en cada corte. El tamaño de su unión depende de E.

En un bloque de posiciones a<b, sea p el número de igualdades a=1, b=a+1, b=6 y q el número de elegidas en E. Denotar por l y h el mínimo y el máximo de p+q entre los quince bloques posibles. El primer k que permite un éxito común y el primero que cubre todas las máscaras en la unión son

    mínimo de max(P,Q) = ⌈ml/2⌉,       máximo de min(P,Q) = ⌊mh/2⌋.

Las cotas siguen de ml≤P+Q≤mh. Para cada extremo t=l,h hay dos bloques comparables coordenada a coordenada que dan los valores ⌊t/2⌋,⌈t/2⌉ en un orden y en el inverso. Se repite uno ⌊m/2⌋ veces y el otro el resto, poniendo primero el menor. Esto alcanza la cota respectiva. Las comprobaciones de los quince bloques para cada una de las veinte ternas están en [TernasOrden](TernasOrden.lean).

| l | h | Ternas | Primer éxito común | Cobertura completa |
|---:|---:|---:|---:|---:|
| 0 | 4 | 6 | 0 | 2m |
| 0 | 3 | 4 | 0 | ⌊3m/2⌋ |
| 1 | 4 | 4 | ⌈m/2⌉ | 2m |
| 1 | 3 | 6 | ⌈m/2⌉ | ⌊3m/2⌋ |

Las seis ternas que alcanzan los dos mejores extremos son 145, 234, 235, 236, 245 y 345. Se escribe 234 por {2,3,4}. Los extremos no deciden por sí solos la cobertura a cortes intermedios.

## Tablas A/B/C/D de Fase 3

En [SQLite](VARIACIONES.md) las cuatro series añaden 726 puntos del [lote](orden_cuatro_20261214.jsonl) y 660 comparaciones en `fase3abcd`. A y B miden la primera regla al inicio y al final. C y D miden la unión en esos cortes. Las dos últimas columnas dan N−C y N−D. Las tablas muestran una selección de cruces.

### Cuatro visitas con el total fijo

En `abc_orden_cuatro` se reutilizan las 8192 máscaras de 85 a 218 con ambas fechas obligatorias. Índice igual al total de visitas. Cada máscara recibe un voto dentro de su grupo. La primera regla exige cuatro visitas desde 85 en un tramo de t fechas y la segunda permite empezar en cualquier fecha del calendario. El corte t empieza en 47. El objetivo se mantiene en cuatro aunque t cambie. En 64 se ha cotejado máscara por máscara con `abc_tramo_cuatro` en el recorte 70.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|4|64|78|0|0|0|0|78|78|
|4|85|78|0|0|0|0|78|78|
|5|58|286|4|20|8|40|278|246|
|5|64|286|4|20|8|40|278|246|
|5|66|286|4|20|8|55|278|231|
|5|69|286|4|35|8|70|278|216|
|6|55|715|37|85|134|237|581|478|
|6|58|715|37|155|134|365|581|350|
|6|64|715|37|155|134|365|581|350|
|6|65|715|37|155|134|365|581|350|
|6|66|715|37|155|134|470|581|245|
|6|69|715|37|245|134|525|581|190|
|7|50|1287|153|321|635|852|652|435|
|7|55|1287|153|321|635|927|652|360|
|7|58|1287|153|531|635|1182|652|105|
|7|64|1287|153|531|635|1182|652|105|
|7|65|1287|153|531|635|1182|652|105|
|7|66|1287|153|531|635|1287|652|0|
|7|68|1287|153|531|635|1287|652|0|
|7|69|1287|153|756|635|1287|652|0|
|8|54|1716|372|708|1433|1631|283|85|
|8|55|1716|372|708|1433|1667|283|49|
|8|57|1716|372|708|1433|1667|283|49|
|8|58|1716|372|1058|1433|1716|283|0|
|8|64|1716|372|1058|1433|1716|283|0|
|9|54|1716|588|1008|1704|1715|12|1|
|9|55|1716|588|1008|1704|1716|12|0|
|10|64|1287|630|1176|1287|1287|0|0|

### Sólo las pendientes en 64

En `abc_rescate_cuatro` se conserva la misma pregunta sobre las 793 máscaras pendientes en 64, corte inicial. No se vuelve a seleccionar la población en los cortes siguientes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2|134|1|0|0|0|0|1|1|
|3|134|13|0|0|0|0|13|13|
|4|65|78|0|0|0|0|78|78|
|4|66|78|0|0|0|0|78|78|
|4|133|78|0|0|0|0|78|78|
|4|134|78|0|78|0|78|78|0|
|5|65|246|0|0|0|0|246|246|
|5|66|246|0|0|0|15|246|231|
|5|69|246|0|15|0|30|246|216|
|5|77|246|0|36|0|71|246|175|
|5|96|246|0|99|0|165|246|81|
|5|112|246|0|141|0|206|246|40|
|5|120|246|0|190|0|235|246|11|
|5|122|246|0|190|0|235|246|11|
|5|123|246|0|246|0|246|246|0|
|5|128|246|0|246|0|246|246|0|
|6|65|350|0|0|0|0|350|350|
|6|66|350|0|0|0|105|350|245|
|6|69|350|0|70|0|160|350|190|
|6|77|350|0|155|0|265|350|85|
|6|96|350|0|288|0|342|350|8|
|6|104|350|0|329|0|349|350|1|
|6|111|350|0|329|0|349|350|1|
|6|112|350|0|329|0|350|350|0|
|7|65|105|0|0|0|0|105|105|
|7|66|105|0|0|0|105|105|0|
|7|68|105|0|0|0|105|105|0|
|7|69|105|0|105|0|105|105|0|

En 66 fechas se recuperan 15+105+105=225 máscaras y quedan 568. Ninguna de esas 225 se cubre empezando en 85. El grupo de seis se agota en 112 y el de cinco en 123. De las 793 iniciales sólo quedan las 14 con dos o tres visitas al permitir las 134 fechas.

El siguiente cruce suma todos los números de visitas. B exige que el tramo empiece en 85. D permite desplazarlo y por eso D−B mide lo que aporta mover el inicio al mismo plazo.

| Fechas | N | A | B | C | D | Pendientes |
|---:|---:|---:|---:|---:|---:|---:|
|65|793|0|0|0|0|793|
|66|793|0|0|0|225|568|
|69|793|0|190|0|295|498|
|111|793|0|575|0|660|133|
|112|793|0|575|0|661|132|
|122|793|0|645|0|690|103|
|123|793|0|701|0|701|92|
|134|793|0|779|0|779|14|

Consulta reproducible en `afirmaciones.db`

```sql
SELECT plazo AS fechas, sum(total) AS N, sum(A) AS A, sum(B) AS B,
       sum(C) AS C, sum(D) AS D, sum(quedan_final) AS pendientes
FROM fase3abcd
WHERE serie='abc_rescate_cuatro' AND plazo IN (65,66,69,111,112,122,123,134)
GROUP BY plazo ORDER BY plazo;
```

### Pares y posiciones elegidas

En `abc_pares_cuatro` un voto corresponde a una máscara extrema en 7m saltos. Para guardar la máscara se numeran las candidatas de 0 a 7m y se omiten los dos extremos, con la primera interior en el bit bajo. El índice concatena m y las tres posiciones. El corte k parte de cero y se comparan P≤k y Q≤k. Para m=2,3 se registran todas las ternas. En m=1,4,5 se sigue 234.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1234|1|15|3|12|6|15|9|0|
|1234|2|15|3|15|6|15|9|0|
|2123|1|105|6|30|12|54|93|51|
|2123|2|105|6|75|12|95|93|10|
|2123|3|105|6|99|12|104|93|1|
|2123|4|105|6|105|12|105|93|0|
|2124|1|105|6|30|11|50|94|55|
|2124|2|105|6|75|11|94|94|11|
|2124|3|105|6|99|11|104|94|1|
|2134|1|105|6|30|11|50|94|55|
|2134|2|105|6|75|11|100|94|5|
|2134|3|105|6|99|11|105|94|0|
|2234|1|105|6|30|12|58|93|47|
|2234|2|105|6|75|12|103|93|2|
|2234|3|105|6|99|12|105|93|0|
|2234|4|105|6|105|12|105|93|0|
|3234|1|490|10|55|20|110|470|380|
|3234|2|490|10|163|20|307|470|183|
|3234|3|490|10|327|20|471|470|19|
|3234|4|490|10|435|20|490|470|0|
|3234|5|490|10|480|20|490|470|0|
|3234|6|490|10|490|20|490|470|0|
|4234|1|1764|15|87|30|174|1734|1590|
|4234|2|1764|15|279|30|555|1734|1209|
|4234|3|1764|15|639|30|1183|1734|581|
|4234|4|1764|15|1125|30|1669|1734|95|
|4234|5|1764|15|1485|30|1761|1734|3|
|4234|6|1764|15|1677|30|1764|1734|0|
|4234|7|1764|15|1749|30|1764|1734|0|
|5234|2|5292|21|423|42|846|5250|4446|
|5234|3|5292|21|1035|42|2043|5250|3249|
|5234|4|5292|21|2025|42|3703|5250|1589|
|5234|5|5292|21|3267|42|4945|5250|347|
|5234|6|5292|21|4257|42|5265|5250|27|
|5234|7|5292|21|4869|42|5292|5250|0|
|5234|8|5292|21|5166|42|5292|5250|0|
|5234|9|5292|21|5271|42|5292|5250|0|

En 2234 con k=2 cada criterio cubre 75 de las 105 máscaras. Su unión llega a 103. Con las posiciones 123 la misma cobertura individual sólo alcanza 95 en la unión. Con k=3 quedan cero y una respectivamente. Es una pregunta de clasificación sobre las máscaras ya seleccionadas, distinta de la búsqueda de cuatro visitas en un tramo.

### Radio alrededor de la media

En `abc_radio_pares` se da un voto por m=1,…,128. El índice es el porcentaje mínimo exigido. El corte es el radio r en milésimas, empezando en cero. La primera regla mide si se alcanza el porcentaje con todas las máscaras de 3m+1 visitas y la segunda lo mide sólo entre las extremas. En ambos casos se centra la proporción P/(3m) en la media de su propia población. Se cuentan las máscaras con multiplicidad exacta, sin muestreo.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|50|30|128|1|105|1|105|127|23|
|50|50|128|1|121|1|121|127|7|
|50|53|128|1|122|1|122|127|6|
|50|54|128|1|122|1|122|127|6|
|50|60|128|1|124|1|125|127|3|
|50|70|128|1|125|1|126|127|2|
|50|100|128|1|127|1|127|127|1|
|50|150|128|1|128|1|128|127|0|
|50|175|128|1|128|1|128|127|0|
|90|30|128|0|0|0|0|128|128|
|90|40|128|0|49|0|49|128|79|
|90|50|128|0|78|0|78|128|50|
|90|80|128|0|110|0|110|128|18|
|90|100|128|0|116|0|116|128|12|
|90|120|128|0|119|0|119|128|9|
|90|130|128|0|121|0|121|128|7|
|90|132|128|0|122|0|122|128|6|
|90|133|128|0|122|0|122|128|6|
|90|140|128|0|122|0|122|128|6|
|90|150|128|0|124|0|124|128|4|
|90|160|128|0|124|0|124|128|4|
|90|175|128|0|124|0|125|128|3|
|90|200|128|0|126|0|126|128|2|
|90|225|128|0|126|0|126|128|2|
|90|300|128|0|127|0|127|128|1|
|90|350|128|0|128|0|128|128|0|
|95|40|128|0|18|0|18|128|110|
|95|80|128|0|100|0|100|128|28|
|95|100|128|0|110|0|110|128|18|
|95|150|128|0|120|0|120|128|8|
|95|157|128|0|121|0|121|128|7|
|95|158|128|0|121|0|121|128|7|
|95|160|128|0|121|0|121|128|7|
|95|175|128|0|122|0|122|128|6|
|95|200|128|0|125|0|125|128|3|
|95|225|128|0|125|0|126|128|2|
|95|300|128|0|127|0|127|128|1|
|95|350|128|0|128|0|128|128|0|

Para m=128 los radios mínimos en milésimas al 50 %, 90 % y 95 % son 13, 33, 38 sin la condición y 55, 136, 162 con ella. Estos valores por m se guardan en [la evidencia](evidencia_orden_cuatro.txt). La columna D del cruce cuenta los m que pasan al menos uno de los dos criterios. Para consultar la cobertura de la segunda población por separado se usa `copa` en `fase3variaciones`.

Por ejemplo, al exigir el 90 %, en el radio 133 pasan 122 de los 128 valores de m en la población libre y ninguno en la filtrada. En 140 siguen pasando 122 en la libre y ya pasan 79 en la filtrada. La unión vale 122 en ambos cortes y por sí sola oculta ese cambio.

## Controles y alcance

* El [programa principal](control_orden_cuatro.py) contrasta en modo de lectura las 8192 máscaras anteriores. Recorre listas de bloques crecientes y calcula las distribuciones grandes sumando por última pareja. El [segundo cálculo](verificar_orden_cuatro.py) verifica cada inicio de tramo con sumas de prefijos, construye las máscaras a partir de las dos filas y usa (5) para m hasta 128. En ambos se comprueba la ley conjunta en 78943 matrices de prueba, una vez por perfiles y otra por evaluación con pesos enteros frente a dos determinantes. Estos ensayos no sustituyen la demostración.
* [OrdenCalendario](OrdenCalendario.lean) comprueba la rigidez, el paso de los índices a las fechas y la garantía de 66. [TernasOrden](TernasOrden.lean) comprueba los testigos comparables, los recuentos de ternas y la aritmética de los umbrales. [RadioPares](RadioPares.lean) comprueba el reparto de dos marcas por bloque en siete saltos y los cortes de la ley límite. Lean 4.32.2 y `#print axioms` sin `sorryAx`. La conexión de las máscaras con las matrices, la identidad de determinantes, el cálculo de momentos y el límite son pruebas escritas.
* La ley uniforme se refiere a máscaras. No proporciona una distribución de orígenes ni decide si la transferencia puede fallar. Para la [pregunta de un solo origen](PAREJAS_LOCALES.md#restricción-para-un-solo-tramo) se ponderan las palabras de paridad según los dos datos simultáneos, visitas y pares. Allí se mide P/V, con una fecha más en el denominador.

Desde esta carpeta, para repetir el cálculo y cotejarlo con la base se ejecuta

```sh
python3 -B control_orden_cuatro.py
python3 -B verificar_orden_cuatro.py
```

El segundo programa admite `--lote` para comprobar las clases antes de actualizar SQLite.
