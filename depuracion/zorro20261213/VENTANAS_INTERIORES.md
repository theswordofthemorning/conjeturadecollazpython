# Gatas y Ratón · Ventanas con pasado y futuro

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Enlace](ENLACE_CORTES.md) · [Retorno](RETORNO_ESTRECHO.md) · [Base](VARIACIONES.md)

**Un fallo de transferencia exige L≥276243.** Si además falta la aproximación de exponente 1907/593 pedida en g=2372, sólo 235810 longitudes quedan abiertas por las dos pruebas de tamaño. La última es 521817. La restricción surge al reservar 64 pasos a cada lado de la ventana y observar qué fase permite el corte largo.

## Enunciado

Para n entero positivo, T divide los pares por dos y toma (3x+1)/2 en impares. Se continúa tras 1. Sean xⱼ=Tʲn e yⱼ=Tʲ(n+1), con pⱼ,qⱼ entradas impares en [0,j) respectivamente. Suponer xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H.

La primera visita de J ocurre en la primera fecha j con Tᵃu=xⱼ para algún entero 0<u<n y 0≤a≤min(j,J). Escribir i para J=1 y h para J=4. Para r=n mod 2ⁱ sea L el menor entero no negativo con r≤1024·2ᴸ. Si falta [el certificado F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo) para transferir la visita a los levantamientos del resto, entonces

    L≥276243,    r>2^276252.

Si h≥i^β con 0≤β≤1, existen enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),
    α=max(152551/47449, 500000β/52411−1).                                  (1)

Los logaritmos son naturales. Basta β=0 si se ignora h. Para exigir α≥17/4 basta β≥1100631/2000000. Las cotas son necesarias. Sigue abierto si hay un origen con el fallo indicado.

## Por qué importa la fase del corte

Usamos [el enlace por estado](ENLACE_CORTES.md#conservar-el-estado-al-partir). Una ventana comienza en j=21+u con fase y=3ʷ/2ᵘ en [1,1+1/22000). La pendiente Wⱼ=3^pⱼ/2ʲ es 3^(14+b)y/2²¹ con b=0 o 1. El código registra b, la terna (z,c,t) y las l paridades izquierdas desde j. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0 o c=3^(z−1)yⱼ−xⱼ para z≥1. Una misma paridad y estado determinan el siguiente estado.

En el corte corto de longitud c₁=125743 el factor de retorno es d=3^79335/2^125743. En el largo c₂=126797 es D=3^80000/2^126797. El primero es menor que uno, el segundo mayor, y D/d=3^665/2^1054<1+1/22000. Si yd≥1 tomar el corto. Si yd<1 tomar el largo. En este último caso se cumplen **dos** restricciones

    1 ≤ yD < D/d,     1 ≤ y < 1/d < 1+1/270000.

La última desigualdad se reduce a 270000·2^125743 < 270001·3^79335. Por tanto en el prefijo de la rama larga se pueden excluir caminos incompatibles con la franja más estrecha. En el prefijo corto se conserva por comodidad la franja ancha completa. Al volver se vuelve a admitir toda la franja ancha en el sufijo. La fase de los caminos relajados todavía puede variar entre pasos.

## Reservar las fechas exteriores

Exigir j−64≥21 y j+l+64 estrictamente anterior a la primera visita de J. Los filtros de [pendiente y terna](RETORNO_ESTRECHO.md#contar-las-ventanas) son válidos en todo ese intervalo. Para cada desplazamiento s desde −64 se prueba la intersección del intervalo de pendientes con las restricciones del estado. En la franja 1/m, para un exponente entero e auxiliar, el intervalo es

    [3ᵉ/2^(21+s), (1+1/m)·3ᵉ/2^(21+s)).

Para desplazamientos negativos e también puede ser negativo. El exponente físico suma w al auxiliar. El cálculo empieza con e=14 en s=0 para la opción baja. Al retroceder un paso, duplica la pendiente y baja e en uno si el extremo superior supera tres veces 999999/1000000. Se coteja cada capa con las potencias racionales por separado.

Sea P la diagonal 0/1 de estados a los que llega al menos un camino desde −64 en la franja ancha. Sea f(l) la columna indicadora de estados en l con alguna continuación hasta l+64 en la misma franja. Se calcula de atrás hacia delante. Sólo se pide existencia. Contar caminos de pasado o de futuro como parte de la palabra volvería a inflar la cota.

Los 342 y 184 estados iniciales admisibles en cero se reducen por P a 87 y 34 respectivamente. La última reducción observada antes del radio 64 ocurre en 13 y 40. Esto no dice que todo estado superviviente tenga pasado infinito o una realización física.

### Sumar las ventanas compatibles

Sea A(l) la matriz de caminos relajados en la franja ancha desde 0 hasta l inclusive. Tomar A₁=A(c₁) y A₂ la matriz hasta c₂ con m=270000. Las filas son estados de entrada y las columnas de salida. Las tres listas de filtros comparten las primeras 129 capas, de 0 a 128 inclusive. En c₁ y c₂ el menor exponente admitido es 14 más 79335 y 80000 respectivamente. Por ello el bit final del prefijo es el inicial del sufijo al retornar. En ambos cortes se admiten las dos alturas con el mismo filtro que en la entrada.

Para k≤128 definir el vector de recuentos y su suma

    Q(l)=P A(l) f(l)                                         si l<c₂+k,
    Q(l)=P A₁ Q(l−c₁)+P A₂ Q(l−c₂)                           si l≥c₂+k,
    Z(l)=1ᵀQ(l).

En el caso de base todo camino físico pasa los filtros y contribuye por su palabra y estado inicial. En el paso recursivo, elegir una realización por código. Escoger el corte según y. El sufijo conserva los 64 pasos de futuro y dispone de los 64 de pasado porque el corte es mayor que 64. La fase de retorno lo habilita para usar el mismo P. Estado de entrada, rama y palabras de ambos trozos recuperan el código. La suma relajada puede repetir códigos y es una cota superior.

Siempre que t≥k, se puede escribir Q(t)=P A(k) w con una columna w no negativa. En el caso de base w incluye el filtro de futuro. Para el resto se extrae el prefijo común de las dos matrices. Su filtro terminal es idempotente. Por tanto el precio de cada rama se compara por coordenadas al terminar k pasos comunes con

    u=1ᵀP A(k),    vᵢ=1ᵀP Aᵢ P A(k),    Mᵢ=máx_{s con u_s>0} vᵢ(s)/u_s.

Si u_s=0 entonces vᵢ(s)=0. El segundo P del numerador es necesario para usar el mismo denominador en la recursión. Para l≥c₂+k, la contribución de la rama es vᵢw≤Mᵢu w=MᵢZ(l−cᵢ). Los dos vectores se computan con enteros.

Escribir s(l)=⌊Rl/100000⌋. Si Mᵢ≤λᵢ·2^s(cᵢ) y λ₁+λ₂=1, la [inducción del enlace](EnlaceCortes.lean) extiende la cota Z(l)≤2^(s(l)+B) a toda longitud a partir del caso de base. Se comprobaron ambas bases hasta 126925, con los extremos incluidos.

| J | R | B | Primer máximo de B | k | λ₁ | λ₂ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 23715 | 13 | 3411 | 103 | 83/100 | 17/100 |
| 4 | 10472 | 14 | 4477 | 95 | 15/16 | 1/16 |

Los pisos en millonésimas de Mᵢ/2^s(cᵢ) muestran lo cerca que queda el borde. Se comparan racionales exactos antes de tomar los pisos.

| J | k | Rama corta | Rama larga | Milésimas admisibles para la corta |
|---:|---:|---:|---:|---|
| 1 | 102 | 852220 | 174464 | Ninguna |
| 1 | 103 | 829442 | 169801 | Sólo 830 |
| 4 | 94 | 972111 | 38072 | Ninguna |
| 4 | 95 | 934374 | 36594 | 935 a 963 |

Las dos k elegidas son las primeras que admiten un reparto real a su tasa. Con R−1 no hay reparto hasta 128. Al dejar la rama larga en la franja ancha tampoco lo hay a las tasas de la tabla. Estas comparaciones se refieren al método de dos cortes y al radio elegido.

## Del código al tamaño

Por el [enlace anterior](ENLACE_CORTES.md#del-cupo-a-la-aproximación) L≥276214 ante un fallo. Tomar l=L−8, N=Z(l) y

    K_J = 25781(N+2)+l+22 ≤ 2^(⌊Rl/100000⌋+B+15).                          (2)

En efecto, para l≥512 y B≥13 se tiene l+51584≤2^(s(l)+B), con 51584=2·25781+22. Se obtiene (2) porque 25782<2¹⁵. También K_J≤2^⌊l/3⌋, suficiente para el coste 10⁷j≤r.

Si la primera visita de J es al menos K_J, usar los comienzos del [muestreo anterior](ENLACE_CORTES.md#por-qué-se-ahorran-ocho-cifras) con índices **1 a N+1**. El primero está al menos 24727 pasos después de 21 y el último está a lo sumo en 21+25781(N+1). A cada lado de las l paridades caben las 64 fechas requeridas. Se repite un código entre N+1 ventanas y se recupera un mismo sitio del representante. Para aplicar el lema anterior sobre índices 0 a N+2 se asignan dos etiquetas distintas, exclusivas de los extremos 0 y N+2.

Para J=1 la repetición da q+1≤K₁. Si i<K₁ se toma q=i−1. En ambos casos vale [la desigualdad de brecha](ENLACE_CORTES.md#del-cupo-a-la-aproximación). La separación ya verificada excluye q≤2^65536 y obliga a

    65536 < ⌊23715(L−8)/100000⌋+28.

En 276242 la derecha vale 65536 y en 276243 vale 65537. Por minimalidad de L, r>512·2ᴸ. Desde L=276243 las dos cotas de exponente para K_J cumplen

    ⌊23715(L−8)/100000⌋+28 ≤ 237245L/10⁶,
    ⌊10472(L−8)/100000⌋+29 ≤ 104822L/10⁶.

Para J=4, si h≥K₄, la repetición antes de h da (q+1)^β≤q+1≤K₄. En caso contrario tomar q=i−1, con (q+1)^β≤h<K₄. Elegir la deducción que da el mayor exponente en (1), posiblemente con otro q. Se obtiene (q+1)^(1+α)≤2ᴸ. Para λ=q log 2−a log 3 y G=⌈1/λ⌉ la misma brecha da 2+1/λ>2304(q+1)^α y por tanto (1).

## Longitudes abiertas en g=2372

Supóngase que falta F(1,i) y que no hay aproximación como en (1) con α=1907/593. Hace falta h<i^(52411/118600), pues para β=52411/118600 el segundo exponente ya alcanza el solicitado. Además se requiere

    276243 ≤ L ≤ 521817,    65536 < ⌊23715(L−8)/100000⌋+28 > ⌊2372L/10000⌋.

Las dos comparaciones se exigen simultáneamente. Para L≥522056 basta quitar los pisos al comparar los términos lineales. Los 238 valores de 521818 a 522055 también se excluyen. En 521817 los términos son 123775 y 123774. En 521816 ambos valen 123774, por lo que esa longitud sí se excluye.

En cada tramo de 2^⌊2372L/10000⌋ fechas anterior a i continúa siendo necesario [15/199<P/V<95/241](ENLACE_CORTES.md#qué-queda-para-las-visitas-y-los-pares). Aquí V cuenta visitas puntuales de cuatro y P las que tienen una anterior en las once fechas precedentes del mismo tramo.

### Conteo de todo el intervalo anterior

Los dos filtros aritméticos se pueden evaluar en las 476131 longitudes de 276214 a 752344. Para comprobar el resultado sin recorrerlas una por una, escribir L=2500m+v con 0≤v<2500. Fijar un ahorro t de paridades y un par (R,b) igual a (23716,32) o (23715,28). Para que S=⌊R(L−t)/100000⌋+b supere tanto 65536 como ⌊2372L/10000⌋ hacen falta y bastan

    2500R m ≥ 100000(65537−b) − R(v−t),
    (59300000−2500R) m ≤ R(v−t) + 100000(b−1−⌊593v/2500⌋).

Para cada v queda un intervalo entero de m que se intersecta con el intervalo original. El segundo coeficiente es 10000 para el enlace anterior y 12500 para la ventana interior. El segundo programa barre directamente cada L.

| Paridades ahorradas | Longitudes | A | B | C | D | Quedan en cero | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 476131 | 0 | 0 | 202369 | 207113 | 273762 | 269018 |
| 4 | 476131 | 0 | 23 | 202369 | 221345 | 273762 | 254786 |
| 7 | 476131 | 0 | 7106 | 202369 | 235577 | 273762 | 240554 |
| 8 | 476131 | 0 | 12281 | 202369 | 240321 | 273762 | 235810 |

La fórmula inicial usa el enlace anterior y la ampliación las ventanas interiores. A y C se calculan con cero paridades ahorradas. A igualdad de ocho, de 463850 longitudes abiertas se pasa a 235810. Dentro de [276243,521817] hay 9765 ya descartadas por los pisos. Los [totales completos](evidencia_ventanas_interiores.txt) aparecen como filas `Intervalo`. Para guardar los cortes por resto en la base se usan 2500 votos, como se detalla a continuación.

## Tablas A/B/C/D de Fase 3

El [lote](ventanas_interiores_20261214.jsonl) tiene 930 puntos, 906 cruces y 350471 votos. Las tablas reproducen una selección de 109 cruces de [afirmaciones.db](../../afirmaciones.db). A y B cuentan la fórmula en el primer corte y en el indicado. C y D cuentan la unión en los mismos cortes. Se muestran N−C y N−D. Aquí todo voto de la primera regla lo conserva la segunda. No se asignan probabilidades a los orígenes.

### Pasado que excluye un estado

En `abc_entrada_interior` el índice es J y el corte el número de pasos de pasado, desde cero hasta 64. Se vota una vez por estado de entrada admitido en cero. En el orden de las ternas (z,c,t) se cuenta desde cero, sumando el número de ternas si el bit es alto. La fórmula descarta el estado si no queda ninguno con los mismos b,z,c. La segunda regla comprueba además t.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|1|342|0|73|0|90|342|252|
|1|7|342|0|143|0|243|342|99|
|1|8|342|0|143|0|243|342|99|
|1|10|342|0|144|0|250|342|92|
|1|12|342|0|144|0|250|342|92|
|1|13|342|0|144|0|255|342|87|
|1|64|342|0|144|0|255|342|87|
|4|1|184|0|41|0|45|184|139|
|4|13|184|0|92|0|129|184|55|
|4|21|184|0|99|0|132|184|52|
|4|29|184|0|111|0|136|184|48|
|4|37|184|0|123|0|142|184|42|
|4|39|184|0|123|0|142|184|42|
|4|40|184|0|135|0|150|184|34|
|4|64|184|0|135|0|150|184|34|

De 12 a 13 pasos antes de uno, la fórmula sigue en 144. Las cinco exclusiones adicionales requieren distinguir el resto módulo 81. Antes de cuatro, de 39 a 40 pasos la fórmula gana doce y la unión ocho.

### El cargo al exigir un futuro

En `abc_cargo_interior` se da un voto a cada entero B de 0 a 25. El corte es la mayor longitud de la base, desde cero. Se pregunta por la suficiencia del cargo en **todas** las longitudes hasta el corte. Ambas reglas exigen pasado y la segunda exige también futuro. El índice J determina la tasa de la tabla de enlace interior.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|2448|26|19|13|20|14|6|12|
|1|2449|26|19|12|20|14|6|12|
|1|3410|26|19|12|20|14|6|12|
|1|3411|26|19|12|20|13|6|13|
|1|126925|26|19|12|20|13|6|13|
|4|4476|26|20|10|22|13|4|13|
|4|4477|26|20|10|22|12|4|14|
|4|4487|26|20|10|22|12|4|14|
|4|4488|26|20|9|22|12|4|14|
|4|126925|26|20|9|22|12|4|14|

En esta pregunta aumentar el tope puede restar cobertura. En 3411 antes de uno deja de servir B=12. En 4477 antes de cuatro deja de servir B=13.

### Tasas del enlace

En `abc_tasa_interior` el índice es J. Por cada k desde 0 hasta 128 se conserva la decisión de la segunda regla de `abc_tasa_enlace` y se compara con las ventanas interiores. Un voto por tasa entera en cienmilésimas de 23710 a 23740 o de 10467 a 10497, según J. Se ensaya la desigualdad entre ramas con reparto real libre. El cargo de base se certifica por separado para las dos tasas elegidas.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|1|31|18|18|21|21|10|10|
|1|46|31|18|23|21|24|10|7|
|1|49|31|18|24|21|25|10|6|
|1|57|31|18|24|21|25|10|6|
|1|65|31|18|25|21|25|10|6|
|1|102|31|18|25|21|25|10|6|
|1|103|31|18|25|21|26|10|5|
|1|128|31|18|25|21|26|10|5|
|4|1|31|16|16|21|21|10|10|
|4|46|31|16|21|21|25|10|6|
|4|76|31|16|24|21|25|10|6|
|4|92|31|16|25|21|25|10|6|
|4|94|31|16|25|21|25|10|6|
|4|95|31|16|25|21|26|10|5|
|4|128|31|16|25|21|26|10|5|

### Aislar el efecto de la fase

En `abc_fase_interior` se mantienen la rejilla, k y el pasado de 64 para ambas reglas. Se cambia únicamente la franja de la rama larga. En los primeros éxitos de las tasas nuevas, el ahorro de fase resuelve una pregunta de las seis pendientes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|1|31|20|20|21|21|10|10|
|1|49|31|20|24|21|25|10|6|
|1|57|31|20|25|21|25|10|6|
|1|102|31|20|25|21|25|10|6|
|1|103|31|20|25|21|26|10|5|
|1|128|31|20|25|21|26|10|5|
|4|1|31|19|19|21|21|10|10|
|4|46|31|19|23|21|25|10|6|
|4|76|31|19|25|21|25|10|6|
|4|94|31|19|25|21|25|10|6|
|4|95|31|19|25|21|26|10|5|
|4|128|31|19|25|21|26|10|5|

### Reparto entre los dos cortes

El índice en `abc_reparto_interior` es R. El corte k parte de cero. Cada entero x de 0 a 1000 representa una cuota x/1000 para la rama corta, con lo que queda para la larga. A las tasas antiguas se recupera el voto de `abc_reparto_enlace`. A las nuevas la prueba anterior falla incluso con reparto real libre, según `abc_tasa_enlace`.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|10472|94|1001|0|0|0|0|1001|1001|
|10472|95|1001|0|0|0|29|1001|972|
|10472|103|1001|0|0|0|31|1001|970|
|10472|128|1001|0|0|0|34|1001|967|
|10473|92|1001|0|100|0|737|1001|264|
|10473|128|1001|0|157|0|749|1001|252|
|23715|102|1001|0|0|0|0|1001|1001|
|23715|103|1001|0|0|0|1|1001|1000|
|23715|110|1001|0|0|0|1|1001|1000|
|23715|111|1001|0|0|0|19|1001|982|
|23715|114|1001|0|0|0|38|1001|963|
|23715|122|1001|0|0|0|49|1001|952|
|23715|128|1001|0|0|0|49|1001|952|
|23716|65|1001|0|87|0|590|1001|411|
|23716|128|1001|0|520|0|762|1001|239|

A la tasa 23715, el reparto 830 entra al pasar de 102 a 103 y sigue siendo el único en 110. Antes de cuatro, la cuota real 15/16 usada en la prueba equivale a 937,5 milésimas y no pertenece a la malla. El intervalo de milésimas enteras se verifica por separado.

### Comparaciones de longitud

En `abc_largo_interior` se toman las 990 longitudes del enlace anterior y se añaden los intervalos enteros 276241 a 276264, 521810 a 522056 y 752338 a 752351, sin duplicar. Se da un voto por L. El corte es el ahorro t desde cero hasta ocho. El índice 65536 pide S≤65536. Los demás índices u piden S≤⌊uL/10⁶⌋. Aquí cada pregunta se comprueba por separado, con las dos fórmulas para S del recuento de todo el intervalo.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|65536|1|1274|221|222|250|251|1024|1023|
|65536|7|1274|221|228|250|257|1024|1017|
|65536|8|1274|221|229|250|258|1024|1016|
|237200|1|1274|217|223|472|477|802|797|
|237200|2|1274|217|229|472|482|802|792|
|237200|3|1274|217|235|472|487|802|787|
|237200|4|1274|217|241|472|503|802|771|
|237200|5|1274|217|251|472|566|802|708|
|237200|6|1274|217|261|472|629|802|645|
|237200|7|1274|217|271|472|693|802|581|
|237200|8|1274|217|280|472|756|802|518|
|237240|7|1274|875|898|964|984|310|290|
|237240|8|1274|875|902|964|985|310|289|
|237245|6|1274|899|915|982|1178|292|96|
|237245|7|1274|899|919|982|1245|292|29|
|237245|8|1274|899|923|982|1274|292|0|
|237250|7|1274|921|941|1164|1274|110|0|
|237250|8|1274|921|943|1164|1274|110|0|
|237270|8|1274|984|1274|1274|1274|0|0|

En la fila 237200 con ocho cifras, 756 cumplen la comparación nueva y 518 no la cumplen. La fila 65536 con ocho cifras gana 29 longitudes. Esta rejilla es más densa en los bordes, y sus fracciones no estiman el porcentaje cubierto en el intervalo entero.

### Exponente e hipótesis sobre cuatro

En `abc_exponente_interior` el índice 1000 indica las unidades de β. Se vota una vez por β=x/1000 con x entero de 0 a 1000. El corte t rebaja el exponente solicitado desde 4,3 hasta (4300−t)/1000. Se compara el [exponente del enlace](ENLACE_CORTES.md#el-problema-y-el-resultado) con (1).

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1000|49|1001|445|450|445|450|556|551|
|1000|50|1001|445|450|445|450|556|551|
|1000|53|1001|445|450|445|450|556|551|
|1000|54|1001|445|450|445|451|556|550|
|1000|55|1001|445|451|445|451|556|550|
|1000|56|1001|445|451|445|451|556|550|
|1000|1083|1001|445|558|445|558|556|443|
|1000|1084|1001|445|558|445|559|556|442|
|1000|1085|1001|445|559|445|1001|556|0|
|1000|1086|1001|445|1001|445|1001|556|0|

Al pedir 3,216 se pasa de 558 a 559 hipótesis cubiertas. Al pedir 3,215 se pasa de 559 a 1001. Se cuantifica la fuerza de una condición necesaria ante un fallo, sin suponer que se pueda realizar ninguna de las hipótesis.

### Restos pendientes desde un corte

En `abc_tramo_interior` el índice 2372 fija g y el corte u parte de 276214. Se da un voto por v=L mod 2500. Se cubre cuando ninguna longitud de ese resto en [u,752344] supera ambos filtros con ocho paridades ahorradas. El último corte 752345 es el control del intervalo vacío.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2372|500000|2500|0|0|0|5|2500|2495|
|2372|505000|2500|0|0|0|524|2500|1976|
|2372|510000|2500|0|0|0|1149|2500|1351|
|2372|515000|2500|0|0|0|1775|2500|725|
|2372|520000|2500|0|0|0|2394|2500|106|
|2372|521000|2500|0|0|0|2473|2500|27|
|2372|521817|2500|0|0|0|2499|2500|1|
|2372|521818|2500|0|0|0|2500|2500|0|
|2372|730000|2500|0|369|0|2500|2500|0|
|2372|740000|2500|0|1370|0|2500|2500|0|
|2372|750000|2500|0|2369|0|2500|2500|0|
|2372|752344|2500|0|2499|0|2500|2500|0|
|2372|752345|2500|0|2500|0|2500|2500|0|

En el corte 521817 queda el resto 1817. En 521818 ya no queda ninguno. En el enlace anterior el último resto abierto era 2344.

```sql
SELECT indice, plazo, total, A, B, C, D, quedan_inicial, quedan_final
FROM fase3abcd
WHERE serie='abc_tramo_interior'
  AND plazo IN (520000,521817,521818,752344,752345)
ORDER BY plazo;
```

## Verificación y límite

El [control](control_ventanas_interiores.py) usa salidas, el menor peso permitido y sumas por destino. El [contraste](verificar_ventanas_interiores.py) reconstruye los padres mediante sitios enteros, usa exponentes absolutos y calcula por separado los filtros en fechas negativas. Los dos comparan por SHA-256 las sumas con y sin futuro y las columnas de los tres enlaces en cada k. Se cotejan los votos anteriores con el lote de origen y los nuevos con la base. Cada voto es una prueba de cobertura en su propia población.

Desde esta carpeta, para reproducir en archivos separados

```bash
python3 -B control_ventanas_interiores.py --procesos 2 --salida /tmp/ventanas_interiores.jsonl > /tmp/ventanas_interiores.txt
cmp /tmp/ventanas_interiores.jsonl ventanas_interiores_20261214.jsonl
cmp /tmp/ventanas_interiores.txt evidencia_ventanas_interiores.txt
python3 -B verificar_ventanas_interiores.py --procesos 2
```

[VentanasInteriores.lean](VentanasInteriores.lean) usa el módulo CupoCorto. Comprueba la fase, la reserva de fechas, las dos etiquetas, la comparación de cupos, el mínimo y el último borde. Se inspeccionaron los nueve enunciados con `#print axioms`. Quedan fuera de Lean la construcción de los vectores y su interpretación física, los certificados numéricos de las matrices y la deducción final con logaritmos. Se mantienen las hipótesis de separación y de codificación.

## Contraste posterior

[El lugar del corte largo](ITINERARIOS.md) compara el coste de cada longitud residual con el máximo B y estudia qué órdenes de cortes admite la fase. Se ensayan k=103 y k=128 en el intervalo entero y por los 2500 restos. Al localizar el único largo y aprovechar el margen de la aproximación quedan 98686 longitudes de las 235810 anteriores en g=2372.
