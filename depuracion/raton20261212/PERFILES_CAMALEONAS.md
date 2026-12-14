# Camaleonas · El valor en el corte

[Imitaciones](CAMALEONAS.md) · [Tres niveles](TRES_NIVELES.md) · [Filtro entre mitades](FILTRO_CAMALEONAS.md) · [Enlace exacto](EMPALME_CAMALEONAS.md) · [Comprobación independiente](control_perfil_camaleonas.py)

**Collatz equivale a que el mínimo del valor en el corte tienda a infinito con la escala.** La afirmación precisa pide que *todos* los cortes admisibles superen cualquier A fijado de antemano, desde cierta escala en adelante. Si Collatz falla, se puede mantener el mismo valor en el corte a escalas arbitrariamente grandes, siempre en una misma fila. [Lean comprueba las dos direcciones](EquivalenciaCortes.lean). Sigue abierto demostrar ese crecimiento.

Sobre enteros positivos usamos T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar. Se sigue iterando después de llegar a 1. Escribimos s(t,y) para el número de entradas impares de índices 0,…,t−1 desde y. La unidad es un paso de T. Una unidad módulo 3 es aquí un positivo no divisible por 3. Todo el criterio es determinista.

## Qué palabras entran

| u | q | d | w | c/b | e/f |
|---:|---:|---:|---:|---:|---:|
| 654 | 412 | 85 | 34 | 41201/65400 | 236/355 |
| 569 | 378 | 120 | 48 | 236/355 | 103/140 |
| 449 | 330 | 200 | 80 | 103/140 | 1/1 |

Tomamos k entero positivo, j=uk, Q=qk. El [perfil](PerfilMaximos.lean) pide un origen y unidad módulo 3 con s(j,y)=Q y un corte entero a con las siguientes propiedades. Ponemos v=s(a,y) y R=2a−5v.

1. k≤50a, a≤(d+2)k y 17≤R≤768.
2. Para todo 0≤t≤a se cumple 0≤2t−5s(t,y)≤R.
3. Para todo a≤t<j se cumple b(Q−s(t,y))>c(j−t).

Así, en los primeros a pasos, tanto los prefijos como los sufijos tienen a lo sumo dos quintos de impares. Después del corte, **todo sufijo no vacío** tiene proporción de impares estrictamente superior a c/b. No se exige esto a cualquier tramo interior.

El corte cae antes de la mitad, 2a<j. Cada prefijo propio no vacío está estrictamente por debajo de la recta entre (0,0) y (j,Q). Antes del corte se usa 2/5<q/u y después se resta un sufijo de pendiente mayor que c/b>q/u. Para h=⌊j/2⌋, p=s(h,y), resulta además 100(Q−2p)>k. Si j es impar, Q−p incluye la última entrada sobrante. Las tres conclusiones están en `cortes_de_perfil`.

## El valor exacto

El [lema del redondeo](TechoDelCorte.lean) sólo necesita que en cada sufijo de los primeros a pasos haya a lo sumo la mitad de impares. Entonces

    T^a(y) = ⌈3^v y / 2^a⌉.

Para verlo, numeramos los impares de ese tramo hacia atrás desde 1. Si el i-ésimo está a distancia ℓᵢ del corte, contando su propia entrada, entonces ℓᵢ≥2i. La diferencia entre T^a(y) y 3^v y/2^a es la suma de 3^(i−1)/2^ℓᵢ. Está entre cero y 1−(3/4)^v. Esto cubre v=0 y a=0. Lean obtiene la misma cota por inducción entera. El control halló 20 439 fallos del redondeo al omitir la condición en longitudes hasta 14.

En particular, para A natural, T^a(y)≤A equivale a 3^v y≤2^a A. La [equivalencia formal](EquivalenciaCortes.lean) se expresa sin redondeos.

    Todo positivo llega a 1
      ↔ para todo A existe K tal que, en las tres filas,
        para todo k≥K y todo perfil (a,y), 3^v y > 2^a A.

Si todos llegan, los positivos hasta A llegan en un plazo común N. El sufijo de longitud dos del perfil tiene dos impares, porque c/b>1/2. Ninguna órbita que haya visitado 1 hasta j−2 puede terminar así, pues alterna 1 y 2. Como j−a≥k, desde k≥N+2 queda descartado T^a(y)≤A.

## Si existiera una órbita que nunca llega a 1

**Elección de una sola fila.** Se avanza hasta una unidad x módulo 3. Una división por dos conserva el factor de 3 y el primer paso impar lo elimina. La [cota de frecuencia](FrecuenciaSesentaTres.lean) da para todo n

    63n < 100s(n,x) + 63(⌊log₂ x⌋+1).

Como 654·63=41202, la diferencia 65400s(n,x)−41201n no está acotada superiormente. En cambio s(n,x)−n≤0. Las pendientes de la tabla están encadenadas, de modo que [existe una fila](MaximosPeso.lean) con b·s(n,x)−cn sin cota superior y f·s(n,x)≤en+B para algún B fijo y todo n. Al cruzar por primera vez alturas cada vez mayores se obtienen récords estrictos en tiempos n arbitrariamente grandes. Si s=s(n,x), se tiene

    b(s−s(t,x)) > c(n−t)   para 0≤t<n.

**Longitud que falta.** Las tres filas satisfacen 5q−2u=752 y 5w=2d. Para un récord suficientemente grande tomamos

    k = ⌊(5s−2n−17)/752⌋,    a = uk−n,    v = qk−s.

La escala crece sin límite porque s/n>c/b>2/5. La división da R=2a−5v entre 17 y 768. Para k≥32768 se tiene a,v≥0, k≤50a y a≤(d+1)k+B. Se comprueba sustituyendo 5s=2n+752k+R en cn<bs, fs≤en+B y s≤n. En particular, (5c−2b)n<b(752k+R) y (5e−2f)n≥f(752k+R)−5B. [El ajuste entero](AjustarMaximos.lean) comprueba las tres filas, incluidos los restos extremos.

**Anteponer los a pasos.** Para cualquier unidad x y cualesquiera a,v con 2a−5v≥17, [se puede construir](PrefijoControlado.lean) una unidad y con T^a(y)=x, peso v y la franja del punto 2. Se usa el [potencial P](PotencialInverso.lean) de período 243, validado en las clases módulo 729. Cumple 0≤P(x)≤13 y permite elegir una preimagen z unidad con 2+P(z)≤5(z mod 2)+P(x).

Al retroceder, sean t los pasos pendientes, r los impares pendientes y D=2t−5r. Mientras r>0 se conserva D≥P del valor actual. Si r=0 o D≥15, se antepone una entrada par y D baja dos unidades. En los demás casos se usa la preimagen del potencial. D baja dos unidades o sube tres, sin sobrepasar 17 en este último caso. Por tanto 0≤D≤R en cada longitud pendiente y al terminar r=0. Leídas hacia delante, estas desigualdades dan la franja. El récord da el punto 3 del perfil.

**Tamaño del origen.** El producto a lo largo del prefijo da 3^v y≤2^a x. Para k≥10(B+⌊log₂ x⌋+400) el coste satisface

    3^(wk) y ≤ 2^(dk+⌊4k/5⌋).                                      (1)

Si v≤wk se usa 3^(wk−v)≤2^(2(wk−v)). Si v≥wk se divide por al menos 2^(v−wk). En ambos casos se aplican a≤(d+1)k+B, 2a−5v≤768 y 5w=2d. El mismo umbral absorbe B para dar a≤(d+2)k.

Así se obtienen [perfiles a escalas arbitrariamente grandes](PerfilMaximos.lean) con (1) y **el mismo T^a(y)=x**. Tomar A=x contradice el crecimiento de los cortes. El teorema `testigos_fijos` conserva x y la fila, sin exigir la existencia de un testigo en cada escala.

## Una cota suficiente más débil que LBH

[MinimosPerfil](MinimosPerfil.lean) muestra que bastaría probar para todos los perfiles desde algún K, incluso retirando los [casos ya resueltos](RestosMitades.lean),

    y · 2^⌊k/6⌋ ≥ [2^u q^q (u−q)^(u−q) / u^u]^k.                     (2)

El miembro derecho es 2^((1−H(q/u))j), con H la entropía binaria de [Rozier](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=4). El [margen de las tres filas](TRES_NIVELES.md) lo acota por debajo por (2^(d+1)/3^w)^k. Las desigualdades (1) y (2) son incompatibles porque ⌊4k/5⌋+⌊k/6⌋<k. Toda pérdida (uk)^C para C natural fijo cabe en 2^⌊k/6⌋ cuando k≥2048 y k≥16(3C)².

Los cuantificadores importan. En la reducción previa se podía elegir una escala común arbitrariamente grande para cada A, con la cota de aquella nota y sin exigir este perfil. Aquí se piden todas las escalas suficientemente grandes sobre una clase más restringida. El [filtro por mitades](FILTRO_CAMALEONAS.md) reduce de nuevo la clase para (2). Ninguna de estas reducciones demuestra (2) en los casos pendientes.
