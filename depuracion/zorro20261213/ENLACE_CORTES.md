# Gatas y Ratón · Enlazar las ventanas en el mismo estado

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Retorno](RETORNO_ESTRECHO.md) · [Márgenes](MARGEN_CORTES.md) · [Visitas y pares](PAREJAS_LOCALES.md) · [Base](VARIACIONES.md)

**Un fallo de transferencia exige L≥276214 y una aproximación de exponente al menos 76273/23727.** Conservar el estado en cada unión mejora el recuento antes de uno y antes de cuatro. Estrechar la franja en la que se eligen los comienzos permite además ahorrar ocho cifras de paridad con el mismo reloj de retornos. Todo el caso g=2373 queda cubierto por la nueva condición aritmética.

## El problema y el resultado

Para n entero positivo, T divide los pares por dos y toma (3x+1)/2 en impares, continuando tras 1. Escribir xⱼ=Tʲn e yⱼ=Tʲ(n+1). Sean pⱼ,qⱼ sus números de entradas impares en [0,j). Exigir xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H.

La primera visita de J es la primera fecha j con Tᵃu=xⱼ para algún 0<u<n y a≤min(J,j). Sean i la fecha de uno y h la de cuatro. Se tiene h≤i. Para r=n mod 2ⁱ tomar L mínimo con r≤1024·2ᴸ. Si falta [el certificado F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo) de la visita para los levantamientos del resto, se cumple

    L≥276214,   r>2^276223.

Además, si h≥i^β con 0≤β≤1, existen enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),
    α=max(76273/23727, 50000β/5243−1).                                    (1)

Los logaritmos son naturales. Sin datos sobre h tomar β=0. Para exigir α=17/4 basta β≥110103/200000. Con h²⁰≥i¹¹ se obtiene α=22257/5243, mayor que 4,245 y menor que 4,25. Son requisitos para un fallo. No se conoce un origen que los satisfaga y falle la transferencia.

## Conservar el estado al partir

Usamos la [codificación del retorno](RETORNO_ESTRECHO.md#contar-las-ventanas) con m=22000. Una fecha de comienzo es j=21+u con 1≤3ʷ/2ᵘ<1+1/m. En ella la pendiente Wⱼ=3^pⱼ/2ʲ es

    (3¹⁴/2²¹)·(3ʷ/2ᵘ)·3ᵇ,    b=0 o 1.

El estado guarda b y la terna (z,c,t), donde z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0 o c=3^(z−1)yⱼ−xⱼ en otro caso. Un código añade l paridades izquierdas. Se exige que j+l sea estrictamente anterior a la visita indicada. Hay 190 ternas para J=1 y 102 para J=4, antes de los filtros de fase. Si se conserva el estado inicial, cada palabra determina su camino. La paridad derecha es la suma módulo dos de la izquierda y c. El resto cambia a 41(3ᵃt+a) mod 81 si la paridad izquierda es a.

Sea A(l) la matriz de conteos relajados. Cada fila corresponde a un estado inicial y cada columna a uno final. Se filtran ambas fechas extremas y las intermedias. En cada paso se permite que el factor inicial varíe dentro de la franja. El índice de fase de salida se refiere al menor exponente admitido por el piso de 999999/1000000 y al siguiente, igual que en el [recuento anterior](RETORNO_ESTRECHO.md#contar-las-ventanas). Se usan los dos cortes

| Nombre | Longitud | Incremento del peso auxiliar |
|---|---:|---:|
| c₁ | 125743 | 79335 |
| c₂ | 126797 | 80000 |

Para cualquiera de los dos cortes el exponente bajo al terminar, en las coordenadas de la ventana grande, es el inicial bajo más el incremento de la tabla. Esto se comprueba en los filtros. Por tanto el estado al terminar, si hubo retorno, es precisamente el estado inicial de la siguiente ventana. En particular la continuidad de la terna y del bit no añade una elección.

### Un recuento que admite el enlace

Fijar un entero k≥0 menor que c₁. Sea Q(l) un vector con una entrada por estado inicial. Con 1 el vector columna de unos, definir

    Q(l) = A(l) 1                                  si l<c₂+k,
    Q(l) = A(c₁) Q(l−c₁) + A(c₂) Q(l−c₂)           si l≥c₂+k.               (2)

En la aplicación k es 65 o 92. La suma Z(l)=1ᵀQ(l) acota todos los códigos realizables. En efecto, por [la partición en dos retornos](RetornoEstrecho.lean) se puede escoger una realización de cada código y uno de los dos cortes que lo hacen volver. El par de palabras, la rama y el estado de entrada recuperan el código original. El producto de matrices sólo combina fragmentos con estado común. Admitir a la vez ambos cortes, caminos relajados e incluso repeticiones dentro del recuento da una cota superior.

Para n≥k se tiene Q(n)=A(k) w para algún vector w no negativo. En el caso de base se prolonga el mismo cálculo desde k hasta n. En el caso recursivo ambas matrices A(c) tienen los mismos k primeros pasos y se suman las continuaciones. El filtro de k es diagonal de ceros y unos y se puede aplicar dos veces. Durante esos primeros k pasos no se vuelve a iniciar la fase. La factorización se refiere a Q, que sí permite combinar las continuaciones relajadas de un mismo estado.

### Cuánto cuesta pegar una rama

Para cada corte c calcular, por estado final s tras los k pasos,

    u = 1ᵀ A(k),   v_c = 1ᵀ A(c) A(k),   M_c(k)=máx_{s con u_s>0} v_c(s)/u_s.

Cuando u_s=0 también v_c(s)=0. Para n=l−c≥k la contribución de la rama es v_c w≤M_c(k) u w=M_c(k) Z(n). La fila inicial de A(k) usa la franja de retorno. Conservar la distribución por estados al terminar c permite estimar el precio de añadir ese prefijo a cualquier continuación. Al aumentar k, cada cociente nuevo es una media ponderada de cocientes anteriores con denominador positivo. El máximo no aumenta.

Sea s(l)=⌊Rl/100000⌋. Se buscan dos proporciones λ₁, λ₂ de suma uno tales que

    M_c₁(k)≤λ₁·2^s(c₁),         M_c₂(k)≤λ₂·2^s(c₂).                         (3)

Si Z(l)≤2^(s(l)+B) en el caso de base, la misma cota se conserva por (2) y (3) porque s(c)+s(l−c)≤s(l). La [demostración en Lean](EnlaceCortes.lean) suma las multiplicidades con la misma continuación y formaliza esta inducción.

| J | R | B | Primer máximo de B | k | λ₁ | λ₂ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 23716 | 17 | 3503 | 65 | 2/5 | 3/5 |
| 4 | 10473 | 21 | 4047 | 92 | 1/4 | 3/4 |

Se verificaron las cotas de base hasta 126925 incluido, suficiente para k≤128. Cada pareja R,k de la tabla usa el menor k que admite algún reparto real para esa R. Para R−1 no sirve ningún reparto hasta 128. Esto sólo cuantifica el método y los cortes elegidos.

Los valores siguientes son pisos en millonésimas de M_c(k)/2^s(c). Las desigualdades se deciden con enteros antes de redondear.

| J | k | Rama corta | Rama larga | ¿Caben juntas? |
|---:|---:|---:|---:|---|
| 1 | 64 | 475657 | 675071 | No |
| 1 | 65 | 377595 | 535897 | Sí |
| 4 | 91 | 278824 | 726657 | No |
| 4 | 92 | 249480 | 650181 | Sí |

Con mitades iguales todavía falla la rama larga en ambos primeros éxitos. Por ejemplo, para J=1, k=65, el porcentaje admisible para la rama corta en milésimas está entre 378 y 464 inclusive. La primera milésima que no cabe por arriba es 465. En J=4, k=92, el intervalo es de 250 a 349 inclusive.

## Por qué se ahorran ocho cifras

Se mantienen los saltos de muestreo de 24727 y 25781, con pesos 15601 y 16266 respectivamente, eligiendo la bajada si no cae bajo uno. Su cociente de factores es 3^665/2^1054, estrictamente menor que 1+1/22906, pero mayor que 1+1/22907. Así, para cualquier 22000≤m≤22906 cada comienzo elegido queda en la franja de anchura relativa 1/m. El recuento anterior en 1/22000 sigue siendo válido. Sólo estrechamos la franja al elegir los comienzos, sin cambiar los conteos.

Fijar m=22160. Sea Xⱼ=Tʲr. Considerar comienzos con 10⁷j≤r. Desde el [suelo del representante](CUPO_RESTO.md#por-qué-el-código-distingue-el-sitio) y la cota de coste, con b el bit del triple y U=3^(14+b)/2²¹,

    U r ≤ Xⱼ ≤ (3r/(3r−j)) Wⱼ r < U·(1+1/m)·(30000000/29999999) r.

Por tanto, para dos comienzos con el mismo bit, la diferencia absoluta es menor que

    Δ(b,m) r,   Δ(b,m)= U·(m+30000000)/(29999999m).

Comprobar 1024·2⁸·Δ(1,m)<81 equivale a limitar esa distancia por 81·2^(L−8) cuando r≤1024·2ᴸ. El menor m entero que pasa con ese coste es **22160**. En la fase baja incluso se puede pagar una cifra más. El valor m=22160 depende de la elección 10⁷j≤r. Se conserva esa misma cota de coste en todas las filas. La desigualdad es suficiente para este método. Fallarla con m menor no demuestra que haya dos sitios distintos en la misma clase.

Con l=L−8, las l paridades comunes fuerzan igualdad módulo 2ˡ. Desde la fecha 21 los sitios del representante coinciden con los del origen módulo 81. Como el resto también está en el código, la diferencia es múltiplo de 81·2ˡ. La desigualdad estricta obliga a la igualdad. [AnchoRetorno](AnchoRetorno.lean) verifica la conservación de la franja, su inclusión en la anterior, la comparación de alturas y esta recuperación.

## Del cupo a la aproximación

Se parte de [L≥276095](MARGEN_CORTES.md). Poner l=L−8. Para cada J basta tomar N=Z(l) y

    K_J = 25781 N + l + 22 ≤ 2^(⌊Rl/100000⌋+B+15).                         (4)

En efecto l+22≤2^(s(l)+B) y 25782<2¹⁵. En ambos casos K_J≤2^⌊l/3⌋ y por 512·2ᴸ<r, incluso el último comienzo antes de K_J satisface 10⁷j≤r. Esto justifica el uso del coste anterior sin suponer la repetición.

Si i≥K₁, caben N+1 comienzos con ventanas anteriores a i. Al repetirse un código se recupera el mismo sitio en el representante. Por [la vuelta o la fecha de uno](CUPO_RESTO.md#dos-maneras-de-obtener-la-misma-desigualdad), existe 1≤q≤i con q+1≤K₁, 3ᵃ<2ᑫ y

    9r ≤ 2(q+1)(G+1) si (G+1)3ᵃ≤G·2ᑫ, para cada entero G positivo.

Si i<K₁ tomar q=i−1 y se obtiene la misma conclusión. La [separación finita](RETORNO_ESTRECHO.md#separación-de-potencias) excluye q≤2^65536 con G=2²⁶q, pues 2²⁷(q+1)²≤2ᴸ. Entonces

    65536 < ⌊23716(L−8)/100000⌋+32.

El último L que no cumple es 276213. De 512·2ᴸ<r se deduce r>2^276223. Con el nuevo mínimo se obtienen las dos comparaciones

    ⌊23716(L−8)/100000⌋+32 ≤ 23727L/100000,
    ⌊10473(L−8)/100000⌋+36 ≤ 10486L/100000.

La primera da (q+1)^(100000/23727)≤2ᴸ. Para la segunda, si h≥K₄, repetir antes de h y usar (q+1)^β≤q+1≤K₄. Si h<K₄ e i^β≤h tomar de nuevo q=i−1 y usar (q+1)^β≤h<K₄. Así (q+1)^(100000β/10486)≤2ᴸ. Elegir la deducción con exponente mayor, que podría usar otro q. Entonces (q+1)^(1+α)≤2ᴸ y el mismo argumento excluye q≤2^65536. Para λ=q log 2−a log 3 tomar G=⌈1/λ⌉. Se sigue 2+1/λ>2304(q+1)^α y se obtiene (1).

### Qué queda para las visitas y los pares

En las [escalas anteriores](PAREJAS_LOCALES.md#restricción-para-un-solo-tramo) se pedía exponente 10000/g−1. La nueva cota general cubre g=2373 sin datos sobre las visitas. En g=2372, si falta F(1,i) y no hay aproximación de exponente **1907/593**, se necesita

    276214 ≤ L ≤ 752344,    h < i^(5243/11860).

La cota sobre h sigue de (1). Para el extremo superior de L basta comparar ⌊23716(L−8)/100000⌋+32 con ⌊2372L/10000⌋. Desde L=752568 basta la comparación sin pisos. Los 223 valores inmediatos anteriores también pasan. El 752344 no pasa. Hay longitudes menores que ya se excluyen mediante los pisos.

En cada tramo de 2^⌊2372L/10000⌋ fechas anterior a i contar V visitas puntuales de cuatro y P que tengan otra dentro de las once fechas anteriores del mismo tramo. Se requiere

    15/199 < P/V < 95/241.

En efecto, en unidades por diez mil fechas se tiene 15<p<95 y 2p+51<v<3p+154 por las cuatro filas (0,−1), (0,1), (−1,2) y (1,−3) de [la tabla de tasas](PAREJAS_LOCALES.md#tasas-y-márgenes). [CupoCorto](CupoCorto.lean) verifica la eliminación y los bordes en L.

## Tablas A/B/C/D de Fase 3

El [lote](enlace_cortes_20261214.jsonl) se registra en [afirmaciones.db](../../afirmaciones.db). A y B cuentan la regla de partida en el primer corte y el nuevo. C y D cuentan la unión en cada corte, aquí igual a la ampliación. Las dos últimas columnas son N−C y N−D. Se conservan 463 puntos y 442 cruces por clase. Las tablas muestran una selección. Ninguna de estas poblaciones asigna una probabilidad a los orígenes físicos.

### El reparto entre las dos ramas

En `abc_reparto_enlace` el índice es J y el corte k cuenta pasos leídos tras cada unión, desde cero. Se vota una vez por entero x de 0 a 1000. Se asigna x/1000 a la rama corta y el resto a la larga. Con las R de (3), la regla inicial exige que el mayor de los dos costes normalizados quepa en ambas cuotas. La ampliada compara cada coste con su propia cuota.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|64|1001|0|0|0|0|1001|1001|
|1|65|1001|0|0|0|87|1001|914|
|1|72|1001|0|0|0|87|1001|914|
|1|73|1001|0|87|0|222|1001|779|
|1|84|1001|0|305|0|407|1001|594|
|1|91|1001|0|305|0|407|1001|594|
|1|92|1001|0|349|0|445|1001|556|
|1|128|1001|0|437|0|520|1001|481|
|4|64|1001|0|0|0|0|1001|1001|
|4|65|1001|0|0|0|0|1001|1001|
|4|72|1001|0|0|0|0|1001|1001|
|4|73|1001|0|0|0|0|1001|1001|
|4|84|1001|0|0|0|0|1001|1001|
|4|91|1001|0|0|0|0|1001|1001|
|4|92|1001|0|0|0|100|1001|901|
|4|128|1001|0|0|0|157|1001|844|

En la fila 65 de uno, todos los repartos cubiertos necesitan distinguir las ramas. Al pasar de 72 a 73 la primera regla gana 87 y la unión gana 135. En `fase3clases`, con J=1, el reparto 400 ya está cubierto en 65 y el 500 sigue fuera hasta 73. En la fila 92 de cuatro, las cien asignaciones de la ampliada quedan fuera con un coste común.

### La tasa que cabe en cada plazo

En `abc_tasa_enlace` se mantiene el mismo reloj. Se da un voto por tasa entera en cienmilésimas, de 23710 a 23740 antes de uno y de 10467 a 10497 antes de cuatro. Se ensaya únicamente la desigualdad de los cortes. La primera regla exige dos mitades, la ampliación permite cualquier reparto real. Se prueban todos los k de 0 a 128. La comprobación del término B para las dos tasas elegidas se hace por separado.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|2|31|18|19|18|19|13|12|
|1|16|31|18|20|18|20|13|11|
|1|32|31|18|21|18|21|13|10|
|1|49|31|18|24|18|24|13|7|
|1|57|31|18|24|18|24|13|7|
|1|64|31|18|24|18|24|13|7|
|1|65|31|18|24|18|25|13|6|
|1|72|31|18|24|18|25|13|6|
|1|73|31|18|25|18|25|13|6|
|1|84|31|18|25|18|25|13|6|
|1|91|31|18|25|18|25|13|6|
|1|92|31|18|25|18|25|13|6|
|1|128|31|18|25|18|25|13|6|
|4|2|31|15|16|16|17|15|14|
|4|16|31|15|18|16|18|15|13|
|4|32|31|15|19|16|20|15|11|
|4|49|31|15|22|16|22|15|9|
|4|57|31|15|22|16|23|15|8|
|4|64|31|15|22|16|23|15|8|
|4|65|31|15|23|16|23|15|8|
|4|72|31|15|23|16|23|15|8|
|4|73|31|15|23|16|24|15|7|
|4|84|31|15|24|16|24|15|7|
|4|91|31|15|24|16|24|15|7|
|4|92|31|15|24|16|25|15|6|
|4|128|31|15|24|16|25|15|6|

Para J=1, de 65 a 73 se conserva la unión de 25 y ya entra en la regla de las mitades la tasa 23716. Para J=4, la tasa 10473 se incorpora en 92 y todavía necesita dos cuotas distintas en 128.

### Cifras y tamaño del representante

En `abc_cifras_enlace` se fija un ahorro de 7, 8, 9 o 10 bits y se mueve m desde 22000. Cada voto es 2t+b, con 513≤t≤1024, r≤t·2ᴸ y b el bit de fase. La primera regla aplica el peor caso b=1 y la ampliada lee el bit. Se exige 2^ahorro·t·Δ<81.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|7|22160|1024|1024|1024|1024|1024|0|0|
|8|22143|1024|1008|1022|1016|1023|8|1|
|8|22159|1024|1008|1022|1016|1023|8|1|
|8|22160|1024|1008|1024|1016|1024|8|0|
|8|22500|1024|1008|1024|1016|1024|8|0|
|8|22906|1024|1008|1024|1016|1024|8|0|
|9|22143|1024|0|0|512|512|512|512|
|9|22159|1024|0|0|512|512|512|512|
|9|22160|1024|0|0|512|512|512|512|
|9|22500|1024|0|14|512|519|512|505|
|9|22906|1024|0|34|512|529|512|495|
|10|22160|1024|0|0|250|256|774|768|
|10|22906|1024|0|0|250|281|774|743|

En m=22159 y ahorro ocho queda un solo voto, el 2049 con t=1024 y b=1. En 22160 entra también ese caso. La prueba usa ocho de manera uniforme.

### Longitud, separación y exponente

En `abc_largo_enlace` se conservan las 850 longitudes del [margen de cortes](MARGEN_CORTES.md#tabla-abcd-de-fase-3) y se añaden las 140 de 276101 a 276240. Ambas reglas usan l=L−corte. El corte varía de cero a ocho. La inicial usa los márgenes diferenciados en hasta siete rondas. Se cotejan los 4250 votos de origen antes de variar l. La nueva usa (4) con J=1. El índice 65536 pide K≤2^65536. Los demás índices x piden K≤2^⌊xL/1000000⌋.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|65536|1|990|110|111|221|222|769|768|
|65536|2|990|110|112|221|223|769|767|
|65536|3|990|110|113|221|224|769|766|
|65536|4|990|110|114|221|225|769|765|
|65536|5|990|110|115|221|226|769|764|
|65536|6|990|110|116|221|227|769|763|
|65536|7|990|110|117|221|228|769|762|
|65536|8|990|110|118|221|229|769|761|
|237250|6|990|0|0|661|677|329|313|
|237250|7|990|0|0|661|681|329|309|
|237250|8|990|0|0|661|683|329|307|
|237260|6|990|0|0|695|710|295|280|
|237260|7|990|0|0|695|712|295|278|
|237260|8|990|0|0|695|715|295|275|
|237265|6|990|0|0|710|724|280|266|
|237265|7|990|0|0|710|726|280|264|
|237265|8|990|0|0|710|728|280|262|
|237270|1|990|0|0|724|726|266|264|
|237270|2|990|0|0|724|728|266|262|
|237270|3|990|0|0|724|752|266|238|
|237270|4|990|0|0|724|814|266|176|
|237270|5|990|0|0|724|876|266|114|
|237270|6|990|0|0|724|937|266|53|
|237270|7|990|0|0|724|990|266|0|
|237270|8|990|0|0|724|990|266|0|
|237275|1|990|0|0|927|988|63|2|
|237275|2|990|0|0|927|990|63|0|
|237275|3|990|0|0|927|990|63|0|
|237275|4|990|0|0|927|990|63|0|
|237275|5|990|0|0|927|990|63|0|
|237275|6|990|0|0|927|990|63|0|
|237275|7|990|0|0|927|990|63|0|
|237275|8|990|0|0|927|990|63|0|
|237300|6|990|227|268|990|990|0|0|
|237300|7|990|227|273|990|990|0|0|
|237300|8|990|227|277|990|990|0|0|
|237372|8|990|990|990|990|990|0|0|
|237375|8|990|990|990|990|990|0|0|
|237400|8|990|990|990|990|990|0|0|

En el índice 65536 la mejora de 110 a 221 con el mismo largo proviene del enlace. Acortar luego la palabra en ocho cifras deja 229 cubiertas. En el lote son precisamente L=276206,…,276213 las que cambian de respuesta por el acortamiento. En la tasa 237270 ya se cubre la rejilla con siete. En la deducción para todo L se usaron ocho.

### Condición sobre la primera visita de cuatro

En `abc_exponente_enlace` se vota por β=x/1000 para x entero de 0 a 1000 en h≥i^β. El objetivo es α≥(4300−corte)/1000. Se compara max(190657/59343,200β/21−1) con (1). El corte inicial es cero.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1000|30|1001|444|447|445|448|556|553|
|1000|49|1001|444|449|445|450|556|551|
|1000|50|1001|444|449|445|450|556|551|
|1000|51|1001|444|449|445|450|556|551|
|1000|54|1001|444|450|445|450|556|551|
|1000|55|1001|444|450|445|451|556|550|
|1000|56|1001|444|450|445|451|556|550|
|1000|57|1001|444|450|445|451|556|550|
|1000|60|1001|444|450|445|451|556|550|
|1000|100|1001|444|455|445|455|556|546|
|1000|200|1001|444|465|445|466|556|535|
|1000|300|1001|444|476|445|476|556|525|
|1000|400|1001|444|486|445|487|556|514|
|1000|500|1001|444|497|445|497|556|504|
|1000|1000|1001|444|549|445|550|556|451|
|1000|1084|1001|444|558|445|558|556|443|
|1000|1085|1001|444|558|445|559|556|442|
|1000|1086|1001|444|558|445|1001|556|0|
|1000|1087|1001|444|558|445|1001|556|0|
|1000|1088|1001|444|1001|445|1001|556|0|
|1000|1089|1001|444|1001|445|1001|556|0|
|1000|1090|1001|444|1001|445|1001|556|0|

En el corte 50 se pide 4,25. Antes se cubría desde x=552 y ahora desde 551. En 1086 se pide 3,214 y ya se cubre a los 1001 sin condición adicional.

### Las preguntas que quedan por orden

En `abc_razon_enlace` los índices 1 y 2 piden respectivamente P/V≤x/1000 y P/V≥x/1000 con V positivo. Un voto por x de 0 a 1000. En ambas reglas se conserva la proyección conjunta de [visitas y pares](PAREJAS_LOCALES.md#qué-añade-contar-los-pares-conjuntamente). Se incorpora la cota general disponible antes y después del enlace. El corte es g desde 2370. Se verifican los 6006 votos previos de los cortes comunes 2370, 2373 y 2374. En 2374 el margen anterior ya cubría por sí solo ambos sentidos.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|2371|1001|67|72|67|72|934|929|
|1|2372|1001|67|76|67|76|934|925|
|1|2373|1001|67|80|67|1001|934|0|
|1|2374|1001|67|1001|67|1001|934|0|
|2|2371|1001|601|604|601|604|400|397|
|2|2372|1001|601|606|601|606|400|395|
|2|2373|1001|601|609|601|1001|400|0|
|2|2374|1001|601|1001|601|1001|400|0|

Para g=2372 la regla conjunta descarta los umbrales bajos hasta 75 inclusive y los altos desde 395. Para g=2373 ahora se cubren todos por el exponente general. La conclusión es que, si falta el certificado, se exige la aproximación correspondiente incluso sin conocer V ni P.

Consulta para reproducir los bordes de reparto y de orden

```sql
SELECT serie, indice, plazo, total, A, B, C, D, quedan_final
FROM fase3abcd
WHERE (serie='abc_reparto_enlace' AND plazo IN (64,65,91,92))
   OR (serie='abc_razon_enlace' AND plazo IN (2372,2373))
ORDER BY serie, indice, plazo;
```

## Verificación y límite

* El [control](control_enlace_cortes.py) propaga por hijos y recupera las huellas de las sumas anteriores. El [segundo programa](verificar_enlace_cortes.py) reconstruye los estados desde sitios enteros, prueba los tres exponentes cercanos y suma por predecesores. Compara 253852 sumas y los dos vectores completos en cada corte y cada k. Las cuatro huellas de la [evidencia](evidencia_enlace_cortes.txt) usan para cada entero dos bytes con su longitud en bits y sus bytes mínimos, de mayor a menor peso. En los perfiles van primero los estados del vector unido y luego los del simple, por bit y terna.
* Lean 4.32.2 y `#print axioms` sin `sorryAx`. Se certifican la comparación local, la inducción a partir de las cotas por estado, la recuperación del sitio y las desigualdades de los exponentes. Quedan como argumentos escritos la inyección física en el grafo, la factorización de las continuaciones, la aplicación con β real y la conclusión logarítmica. El recuento finito y la separación hasta 2^65536 aparecen como hipótesis.
* Las [ventanas interiores](VENTANAS_INTERIORES.md) incorporan la fase que permite elegir la rama larga y exigen L≥276243. Queda estudiar la compatibilidad a lo largo de dos cortes. Si la fase normalizada es w y el factor de bajada del corte es ℓ, al elegir la rama corta se sabe wℓ≥1 y al elegir la larga se sabe wℓ<1. Para mantener la prueba por estado hay que comprobar que los primeros k filtros siguen siendo comunes al refinar los dos intervalos. La transferencia sin límite de fecha sigue abierta.

Desde esta carpeta se reproducen el cálculo y el contraste con la base mediante

```sh
python3 -B control_enlace_cortes.py --procesos 2
python3 -B verificar_enlace_cortes.py --procesos 2
```

El segundo admite `--lote` antes de reconstruir la base.
