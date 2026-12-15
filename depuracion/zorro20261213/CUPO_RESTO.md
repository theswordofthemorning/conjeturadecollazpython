# Gatas y Ratón · La visita de uno al representante mínimo

14 de diciembre de 2026 · [Método de Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [El levantamiento cero](CALENDARIO_UNO.md) · [Reloj de cuatro](RELOJ_CUATRO.md) · [SQLite](VARIACIONES.md)

**La visita física hasta K equivale al certificado afín hasta K para cada presupuesto de cero a quince pasos si K≤2⁴⁰⁹⁶.** No hay tope adicional para la fecha H de fusión. La demostración combina razonamiento escrito, dos cálculos enteros independientes y lemas de Lean. No se supone una cota externa para logaritmos en este resultado.

Para una excepción posterior sería necesaria una aproximación racional excepcional por debajo a log 2/log 3. Si las primeras visitas de uno y cuatro coinciden, la exigencia es mayor. Las consecuencias de dos prepublicaciones recientes se enuncian por separado.

El [retorno a una franja estrecha](RETORNO_ESTRECHO.md) amplía K hasta 2^65536, y exige un resto superior a 2^275994 para cualquier fallo de uno. Aquí se conserva la demostración del primer alcance.

## Dominio y reducción

T(x) divide por dos en pares positivos y toma (3x+1)/2 en impares, continuando tras 1. Para n positivo escribimos xⱼ=Tʲn, yⱼ=Tʲ(n+1) y pⱼ,qⱼ para las cantidades respectivas de entradas impares en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H, con x_H=y_H y p_H=q_H. Para 0≤K≤H se comparan dos preguntas.

* V(J,K) pide 0<u<n y Tʲu=xᵢ en alguna fecha i≤K con j≤min(i,J).
* F(J,K) pide una fecha i y un j con esos límites y, para r=n mod 2ⁱ, unos enteros 0<m<r y 0<b≤2ⁱ tales que Tʲ(m+bt)=Tⁱ(r+2ⁱt) para todo entero t≥0. No se exige el marco para los demás levantamientos.

Por [la reducción a uno](AdelantoCuatro.lean), `Cuarta.bastaUno`, basta probar V(1,K) ⇒ F(1,K). Supongamos que falta la transferencia y sea i la primera fecha de uno. El [resultado de escala](ESCALA_PREFIJO.md), el [umbral exacto](CALENDARIO_UNO.md#la-visita-en-los-levantamientos) y [Franjas.Cuenta.tamano](CupoResto.lean) dan

    1617916032 < i ≤ K,     n ≥ 2ⁱ,     6·10¹⁸ ≤ r < 2ⁱ,
    Xⱼ=Tʲr ≥ r para j≤i,     m=(2Xᵢ−1)/3 ≥ r,     2·3^(pᵢ−1) < 2ⁱ.

La última visita inversa es impar por el suelo y el resto módulo tres se conserva. El prefijo de paridades de r hasta la entrada i−1 coincide con el de n. Se usa la menor L con r≤1024·2ᴸ, de modo que L≥53 y r>512·2ᴸ.

## Dos maneras de obtener la misma desigualdad

Llamaremos q al exponente binario de una comparación, distinto de los pesos derechos qⱼ. Buscamos enteros 1≤q≤i y a≥0 con

    3ᵃ < 2ᑫ,     9r ≤ 2(q+1)(G+1)  siempre que (G+1)3ᵃ ≤ G·2ᑫ.     (1)

Aquí G es un entero positivo. En una trayectoria de z que no baja de z hasta el paso d, con P entradas impares, [CuentaImpares.lean](CuentaImpares.lean) prueba

    (3z−P)·2ᵈ·Tᵈz ≤ 3z·3ᴾ·z.

Se puede usar la resta truncada. El paso par conserva la estimación. Para el paso impar se usa (3z−P−1)(3X+1)≤3(3z−P)X cuando X≥z y 3z>P. Si 3z≤P la cota ya es trivial.

**Primera vía.** Se toma q=i−1 y a=pᵢ−1. Aplicando el coste a r y usando 3m+1=2Xᵢ y m≥r sale (3r−pᵢ)2ᑫ≤3r·3ᵃ. Por tanto 3r≤pᵢ(G+1). De 3ᵃ<2ᑫ se deduce 3a<2q pues 8<9. Así 3pᵢ≤2(q+1), lo que da (1).

**Segunda vía.** Si Xⱼ=Xₖ para 21≤j<k≤i, la trayectoria del representante tiene un ciclo de longitud q=k−j, tal vez no primitiva. Se toma el mínimo z≥r de la vuelta y su peso a. Por la pendiente 3ᵃz≤2ᑫz, con desigualdad estricta por paridad. El mismo coste da 3r≤3z≤a(G+1), suficiente para (1). [CicloResto.lean](CicloResto.lean) prueba esta vía y su combinación con la primera. La repetición sólo se usa en el representante. No se infiere ninguna repetición del origen levantado.

## Cómo limitar q sin conocer i

Para 21≤j<i escribimos Wⱼ=3^(pⱼ)/2ʲ. Por el suelo, el techo y [el coste anterior](CostoEscala.lean) se cumplen

    (3n−j)xⱼ ≤ 3n²Wⱼ,      Wⱼ ≤ xⱼ/n.

De n≥2ⁱ e i>1617916032 resulta j/(3n)<10⁻⁶. En particular Wⱼ>0,999999. Si xⱼ≡2 módulo tres, la ausencia de visita de uno fuerza 2xⱼ>3n, luego Wⱼ>1,5·0,999999. Por arriba Wⱼ≤17/2 y si qⱼ=pⱼ+1 también Wⱼ≤17/6 por la pendiente derecha.

### Cuántas palabras se admiten

En una ventana de L entradas se guarda la terna inicial (z,c,t) con z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0, o c=3^(z−1)yⱼ−xⱼ para z≥1. Además se guarda b=⌊R Wⱼ⌋ y la palabra de L paridades izquierdas. R vale 16 o 32. Aquí b sólo designa la franja.

* Antes de la primera visita de uno se está en las 190 ternas de [UnaDatos](UnaDatos.lean). La [marca de uno](UnaMarca.lean) ya da una visitante, así que no puede haber ocurrido antes. Si uno y cuatro llegan juntos se puede usar el conjunto más pequeño de 102 ternas de [MarcaCuatroDatos](MarcaCuatroDatos.lean), por [Simultanea.previa](Simultanea.lean).
* En cada prefijo de longitud s y peso e la pendiente es Wⱼ·3ᵉ/2ˢ. Se descarta cuando [b/R,(b+1)/R) multiplicado por 3ᵉ/2ˢ no puede superar el piso o queda por encima del techo. Se permite una intersección distinta en cada prefijo. La igualdad en el techo se excluye porque el 17 no divide una potencia de tres. Las alturas en las fechas usadas nunca igualan el techo de pendiente.
* Se propagan las dos paridades, la izquierda a y la derecha (a+c) mod 2. El resto pasa a 41(3ᵃt+a) mod 81. Se cuenta cada palabra y franja inicial posibles, incluso si luego la trayectoria no puede fusionarse. Se incluyen los filtros de los dos extremos de la ventana.

Sea N el total así obtenido. Los [cupos](cupos_resto.txt) los calculan dos programas. Uno avanza por hijos de la terna inicial. El otro construye predecesores con sitios físicos, calcula los extremos admisibles de b por división entera y suma por destino. Coinciden en los 3072 enteros. Para la longitud cero se cuenta también el estado inicial.

### Por qué el código distingue el sitio

Usamos N con 256(N+21)≤r. Si i≤N+L+21, la primera vía ya da q≤N+L+21. En otro caso se toman N+1 comienzos j=21,…,21+N. La última ventana acaba antes de i.

Para esos j, sean b₀=⌊16Wⱼ⌋≤135 y X=Xⱼ. Conocer b a resolución 32 también determina b₀. Usando el coste anterior en r y j≤r/256,

    Wⱼ r ≤ X ≤ (768/767)Wⱼ r,
    b₀r ≤ 16X,     767·16X < 768(b₀+1)r.

Dos sitios en la misma franja distan menos que 903r/(16·767)<81·2ᴸ. Si coinciden los códigos, coinciden módulo 81 porque Xⱼ≡xⱼ módulo 81 desde 21. También coinciden módulo 2ᴸ por las paridades comunes. Por coprimalidad son el mismo entero. [FranjaResto.lean](FranjaResto.lean) comprueba las desigualdades y esta recuperación. El principio del palomar da la segunda vía con q≤N.

En consecuencia basta descartar (1) para

    q ≤ min(i, N+L+21).

[CupoResto.lean](CupoResto.lean) formaliza la reducción con el número de códigos y la separación como premisas explícitas. El cálculo de ambas premisas se detalla a continuación.

## La separación por fracciones vecinas

Se mantienen a/b>log 2/log 3>c/d con ad−bc=1. Aquí las letras designan sólo las dos fracciones. Se parte de 1/1 y 0/1 y se sustituye el extremo correspondiente por la mediante mientras b+d no supere el límite. Las distancias positivas a log 3 y log 2 se expresan como a log 3−b log 2 y d log 2−c log 3.

Si 3ᵖ<2ᑫ con q<b+d, entonces p/q≤c/d. En efecto, entre dos vecinas toda fracción tiene denominador al menos b+d, por las dos diferencias enteras de productos cruzados. Poniendo m=aq−bp≥1 y w=cq−dp≥0 se tiene (p,q)=m(c,d)−w(a,b). Por tanto

    q log 2−p log 3 ≥ d log 2−c log 3.

Con una cota inferior positiva λ del lado derecho sirve G=⌈1/λ⌉, pues exp(λ)≥1+λ. A medida que crece el tope de q basta guardar los cambios de vecino inferior. Para cada q se puede usar el último registro con d≤q.

El [control principal](control_cupo_resto.py) usa unidades de 2⁻⁸²⁵⁶ y calcula log(1+1/m) por 2·atanh(1/(2m+1)), para m igual a 1 y 2. Se redondea cada término hacia abajo. Al desaparecer el numerador entero, la cola suma menos de dos unidades por la razón geométrica a lo sumo 1/9. Se añade también una unidad por término calculado. En cada resta se toman extremos opuestos y se comprueba el signo.

El [segundo control](verificar_cupo_resto.py) usa la serie alternada para log(3/2) y log(4/3), unidades de 2⁻⁸⁵⁰⁰ y el algoritmo de Euclides por cocientes. El error por distancia se acota uniformemente con los coeficientes hasta 2⁴⁰⁹⁶. Para varias actualizaciones seguidas del vecino inferior basta verificar los dos extremos del lote al controlar el producto del denominador por la distancia inferior, que es cóncavo en el índice del lote.

Ambos cálculos alcanzan el límite con 27697 mediantes. Dan 3013 como mayor techo entero de G/d en su control uniforme. Para el argumento basta

    G ≤ 2²⁰ q  para 1≤q≤2⁴⁰⁹⁶.

### Ventanas de 53 a 511 entradas

Para cada L, R=16, N el cupo de uno y r₀=max(6·10¹⁸, 512·2ᴸ+1), se verifica

    256(N+21)≤r₀,     K₀=N+L+21≤2⁵¹²,     2(K₀+1)(G+1)<9r₀.

Se usa G para todo q≤K₀. Esto contradice (1), incluso si i no tiene tope. El borde más ajustado está en L=53. Se obtienen N=2459542738, K₀=2459542812 y G=9447912336 por la fracción 397573379/630138897. La comparación por número de pasos en vez de impares deja fuera L=53 y 54.

### Ventanas desde 512

Con R=32 se comprueba por potencias enteras en 512≤L≤1023 lo siguiente.

| Población | Cota de N+L+22 | Exponente γ |
|---|---|---|
| Antes de uno | 2^(9L/32) | 9/32 |
| Antes de uno si empata con cuatro | 2^(4L/25) | 4/25 |

Para L mayor se parte en longitudes de 512 a 1023, por ejemplo bloques de 512 y el resto añadido al último. Se guarda el código de cada bloque y se multiplica el número de opciones. La palabra completa y la primera franja se recuperan. La suma de longitudes y 22 se absorbe en el producto porque (N₁+L₁+22)(N₂+L₂+22)≥N₁N₂+L₁+L₂+22. Así se mantiene N+L+22≤2^(γL), con N el cupo producto. Esto implica 256(N+21)≤r.

Si i≤2⁴⁰⁹⁶, se usa la cota de G para el q dado por (1). Con γ=9/32,

    2(q+1)(G+1) ≤ 2²¹(q+1)² ≤ 2^(21+9L/16) < 9r.

Queda probado el resultado anunciado. El exponente 4096 es el alcance elegido para la separación exacta. No se afirma que sea el último posible.

## Qué exigiría un fallo posterior

Escribamos λ=q log 2−a log 3>0 para la pareja de (1). Debe cumplirse q>2⁴⁰⁹⁶, pues la contradicción usa ese límite sólo en q. Sin imponer otro tope se puede tomar G=⌈1/λ⌉ en (1). Como r>512·2ᴸ y q+1≤2^(γL),

    2+1/λ ≥ G+1 ≥ 9r/(2(q+1)) > 2304(q+1)^(1/γ−1).

En particular hace falta

    0 < λ < 1 / (2048·(q+1)^α),
    α = 23/9 en general,      α = 21/4 en el empate.

Para un empate fuera del resto 47 módulo 81 ya se dispone de la [inversa de un paso con margen](TAMANO_VISITANTE.md#tres-inversas-en-la-misma-escala). Los dos resultados siguientes son **condicionales** y no intervienen en el tope finito.

* Si se aplica el [teorema 1.2 de Sadeghi, Ma y Pasumarthi](https://hexagonmath.org/pdf/2612.01142v1), con K=a y L=q−a en la notación de los autores, se excluyen todos los empates excepcionales. En efecto a≥2 por la pequeñez de λ, a<q y su cota exp(−4,235(0,46057+log a)) supera 1/(32·q^4,235). Es más fuerte que la exigencia con α=21/4. Su exponente no basta para α=23/9.
* Si se aplica la [prepublicación de Chudnovsky](https://arxiv.org/abs/2611.30820) a los racionales multiplicativamente independientes 2 y 3, con término constante cero y ε=1/2, se obtiene λ≥C q^(−5/2) con C>0 no explícito. Al ser 5/2<23/9 quedarían sólo finitos q. Para cada uno, (1) acota r y por tanto L y N. Si un mismo r admitiese excepciones con i arbitrariamente grande, la segunda vía produciría una repetición de su órbita. La pendiente de cada vuelta es estrictamente menor que uno y por tanto Wⱼ acabaría bajando de 0,999999. Hasta i, los pesos de r coinciden con los de n, contradicción. Así sólo quedarían finitas primeras fechas excepcionales, sin cota numérica de la última.

No se han auditado aquí las pruebas de esas dos prepublicaciones. Una cota asintótica sin constante efectiva no excluye un intervalo intermedio. Sigue abierta la transferencia universal.

La [aplicación posterior a dos fechas](FECHAS_JUNTAS.md#aplicación-a-la-transferencia) obtiene α=17/4 si la primera fecha h de cuatro cumple h²⁵≥i²¹, aun sin empate.

Las [elecciones intermedias](INTERMEDIAS.md#cuánta-información-se-puede-guardar) dan una cota inferior al número de palabras que deben admitir los recuentos antes de uno si sólo se usa el marco.

## Tablas A/B/C/D de Fase 3

En cada serie se mantiene fija la población de la fila. A y B miden la fórmula en el corte inicial y en el indicado. C y D miden la unión en los mismos dos cortes. Las columnas finales cuentan N−C y N−D. La N de estas tablas es el tamaño de la población, distinto del cupo de códigos usado en la prueba.

### Fecha, firma y cifras del origen

En `abc_impares_resto`, de [afirmaciones.db](../../afirmaciones.db), se parte de las 39258 filas de `fase3ramas`. Para cada primera fusión H hay un voto por fecha i y modo. Se codifica 4i+modo en el resto. El modo 0 es empate con Xᵢ≡47 módulo 81, el 1 agrupa los demás empates y el 2 corresponde a cuatro anterior. Se fija fecha y peso p. El corte l revela l cifras bajas, desde cero. Se requiere cubrir todos los prefijos del grupo. Para B=2ⁱ, Δ=B−2·3^(p−1), la fórmula pide 3(r mod 2ˡ)Δ>iB y la mejora reemplaza i por p. El [coste por impares](CuentaImpares.lean) permite esa sustitución.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|126|7|8|0|5|0|5|8|3|
|126|10|8|0|7|0|7|8|1|
|126|12|8|0|8|0|8|8|0|
|145|7|26|0|9|0|16|26|10|
|145|10|26|0|24|0|25|26|1|
|145|12|26|0|26|0|26|26|0|
|164|6|39|0|2|0|5|39|34|
|164|7|39|0|11|0|23|39|16|
|164|8|39|0|25|0|29|39|10|
|164|9|39|0|31|0|35|39|4|
|164|10|39|0|35|0|37|39|2|
|164|11|39|0|35|0|37|39|2|
|164|12|39|0|39|0|39|39|0|

En H=164 los 39 grupos representan 31 fechas. Con once cifras la mejora cubre los dos modos de la fecha 112 que faltaban, códigos 448 y 450. Quedan 264 y 526, es decir el empate de 66 con resto 47 y la visita de 131 posterior a cuatro. Con doce cifras se cubren ambos. La comparación de los representantes más próximos a m=r se hace por productos enteros. Sólo se redondean las columnas de la derecha para presentación.

| Modo | Grupos | Prefijos | Clases módulo 2ᴴ | Fecha más próxima | Mínimo (r−m)/r | Diferencia Δ/B−(r−m)/r allí |
|---|---:|---:|---:|---:|---:|---:|
|0|12|901|3001856824|66|1,139745 %|1,108·10⁻¹⁷|
|1|7|247|727887|90|15,448630 %|1,589·10⁻²⁵|
|2|20|35904|381786|131|2,266500 %|2,620·10⁻³⁵|

### Longitud disponible para contar palabras

En `abc_cupo_uno` se da un voto a cada longitud L de 53 a 511. El resto es L. Se permiten bloques de tamaño s hasta el corte, inicialmente 32. Para cada s se parte L en bloques de s y un resto, y se toma el menor producto de cupos disponible. Se usa R=16. Se exige 256(N+21)≤r₀ y K₀≤2⁵¹². La fórmula compara (G+1)(K₀+1)<3r₀. La segunda regla usa los impares, 2(G+1)(K₀+1)<9r₀. Se mide dónde deja de alcanzar la prueba, sin afirmar que haya fallos físicos en las longitudes pendientes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|511|52|459|0|0|0|0|459|459|
|511|53|459|0|0|0|1|459|458|
|511|54|459|0|0|0|2|459|457|
|511|55|459|0|1|0|3|459|456|
|511|64|459|0|14|0|18|459|441|
|511|72|459|0|133|0|147|459|312|
|511|80|459|0|345|0|355|459|104|
|511|96|459|0|432|0|437|459|22|
|511|104|459|0|444|0|448|459|11|
|511|110|459|0|455|0|458|459|1|
|511|111|459|0|456|0|459|459|0|
|511|112|459|0|457|0|459|459|0|
|511|511|459|0|457|0|459|459|0|

Con corte 110 queda L=111, que se recupera a 111. La fórmula por sí sola deja L=53 y 54 incluso con todas las longitudes disponibles.

`abc_cupo_empate` conserva el mismo ensayo con las ternas previas al empate. Con 68 queda L=69 y al pasar a 69 ya bastan ambas pruebas.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|511|40|459|0|7|0|8|459|451|
|511|48|459|0|276|0|288|459|171|
|511|52|459|0|418|0|423|459|36|
|511|53|459|0|426|0|430|459|29|
|511|60|459|0|449|0|450|459|9|
|511|64|459|0|453|0|454|459|5|
|511|68|459|0|458|0|458|459|1|
|511|69|459|0|459|0|459|459|0|
|511|70|459|0|459|0|459|459|0|
|511|511|459|0|459|0|459|459|0|

### Exponente necesario en los bloques largos

`abc_exponente_ventana` da un voto a cada longitud L de 512 a 1023. Se empieza en 100 milésimas. Al corte t se exige (N+L+22)^1000≤2^(tL). La fórmula admite las 190 ternas anteriores a uno. La segunda regla presupone empate y emplea las 102 ternas correspondientes. El cambio de población de trayectorias se declara porque la regla adicional sólo sirve en ese caso. Los votos siguen siendo las mismas longitudes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1023|143|512|0|0|0|0|512|512|
|1023|144|512|0|0|0|5|512|507|
|1023|150|512|0|0|0|322|512|190|
|1023|158|512|0|0|0|509|512|3|
|1023|159|512|0|0|0|512|512|0|
|1023|160|512|0|0|0|512|512|0|
|1023|250|512|0|0|0|512|512|0|
|1023|263|512|0|0|0|512|512|0|
|1023|264|512|0|1|0|512|512|0|
|1023|270|512|0|280|0|512|512|0|
|1023|280|512|0|497|0|512|512|0|
|1023|281|512|0|511|0|512|512|0|
|1023|282|512|0|512|0|512|512|0|

Los umbrales de cobertura total son 282 y 159 milésimas. Para las desigualdades teóricas se comprobaron directamente 9/32 y 4/25. Estos umbrales describen las cotas del recuento concreto, sin afirmar que sean los exponentes óptimos del problema.

## Controles y alcance de Lean

Desde esta carpeta, con la [base de afirmaciones](../../afirmaciones.db) disponible, el [generador](control_cupo_resto.py) reproduce el [lote](cupo_resto_20261214.jsonl), los [cupos](cupos_resto.txt) y la [evidencia](evidencia_cupo_resto.txt). El [verificador](verificar_cupo_resto.py) no importa el generador.

```bash
python3 -B control_cupo_resto.py --salida cupo_resto_20261214.jsonl --cupos cupos_resto.txt
python3 -B verificar_cupo_resto.py
```

Lean 4.32.2 compila [CuentaImpares](CuentaImpares.lean), [CicloResto](CicloResto.lean), [FranjaResto](FranjaResto.lean) y [CupoResto](CupoResto.lean) en ese orden tras UmbralUno y DemoraExacta. Los `#print axioms` usan a lo sumo propext, Classical.choice y Quot.sound. En `Franjas.Cuenta.transferencia` quedan como argumentos `Cupo`, cuando hace falta, y `Distancias`. Las tablas, la traducción de las trayectorias al recuento, el producto de bloques y la verificación logarítmica son prueba escrita y cálculo exacto fuera de Lean. No se han enumerado las fechas hasta 2⁴⁰⁹⁶.
