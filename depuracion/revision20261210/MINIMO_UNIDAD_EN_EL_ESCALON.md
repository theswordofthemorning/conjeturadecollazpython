# Un visitante menor coprimo con tres en el escalón crítico

Usamos el atajo positivo T y el mínimo b entre los miembros coprimos con tres de una componente ajena al 1, como en [el escalón de 64](ESCALON_SESENTA_Y_CUATRO.md). La palabra ya conocida de [cobertura](COBERTURA_DE_VISITAS.md) con origen (8b−5)/9 admite una aplicación directa al mínimo.

En los dos cilindros b≡40,67 mod 81 del conjunto E, escribimos b=27u+13. La cadena exacta es

    24u+11 → 36u+17 → 54u+26 → 27u+13.

Las dos primeras salidas son impares y la tercera es par. El origen es positivo, menor que b y vale 2 módulo 3, incluso en el borde u=0. Por tanto ningún miembro de esos dos cilindros puede ser el mínimo coprimo con tres de su componente. En particular esto se sabe antes de exigir P₆₄. El mismo argumento vale para toda la clase 13 módulo 27.

En el período 26244 del escalón, cada uno de esos dos cilindros junto con b≡7 mod 12 tiene 81 representantes (el módulo conjunto es 324). De los 236 residuos de E se eliminan 162 para el argumento del mínimo; sobreviven 74. La fracción eliminada dentro de E es 81/118. La reducción se refiere a candidatos a mínimo, no a una caída de la propia órbita bajo b. Entre las cinco parejas críticas de la tabla del [plan](CIERRE_Y_RUTAS_20261211.md), se aplica a 7195, 11623 y 12703 con orígenes 6395, 10331 y 11291 respectivamente.

Consecuencia para la equivalencia escrita del escalón: basta exigir la caída ordinaria P₆₄ y el escalón adicional sobre los diez cilindros restantes. En efecto, si existe una componente ajena al 1, el certificado ordinario excluye su mínimo fuera de E, la cadena anterior lo excluye en los dos cilindros y la caída estricta lo excluye en los diez restantes. Bajo Collatz se satisfacen ambas exigencias. Prueba escrita por composición con el resultado del escalón; formalización Lean específica pendiente.

## Primer descenso en los cinco cilindros binarios

Para cada fila y cada entero k≥0, sea n=b+2ʲk. Su primer descenso estricto ocurre exactamente en j, y Tʲ(n)=y+3ˢk. El primer descenso de la semilla 64n+35 bajo n ocurre en j+6 cuando n pertenece a E, por el empalme del escalón.

| b | j | s (salidas impares) | y |
|---:|---:|---:|---:|
|7195|50|31|3949|
|7963|72|45|4984|
|10879|39|24|5590|
|11623|48|30|8503|
|12703|69|43|7066|

En el prefijo de longitud i≤j, la diferencia entre los valores de las dos trayectorias es 2^(j−i)3^sᵢ k, con sᵢ las salidas impares desde b hasta ese instante. Se prueba por inducción: para i<j la diferencia es par y la siguiente salida multiplica la diferencia por 1/2 o 3/2. En cada fila, los prefijos i<j satisfacen Tⁱ(b)≥b y 3^sᵢ≥2ⁱ, y al final ambas desigualdades son estrictamente inversas. Esto incluye el borde k=0 y demuestra la primera caída para todos los traslados. Los prefijos se pueden reproducir con el siguiente cotejo entero:

```python
for b, j, s, y in [(7195, 50, 31, 3949), (7963, 72, 45, 4984),
                   (10879, 39, 24, 5590), (11623, 48, 30, 8503),
                   (12703, 69, 43, 7066)]:
    valor, impares = b, 0
    for i in range(j):
        assert valor >= b and 3**impares >= 2**i
        impar = valor % 2
        impares += impar
        valor = (3*valor + 1)//2 if impar else valor//2
    assert (impares, valor) == (s, y) and y < b and 3**s < 2**j
```

Para cruzar **cada** fila con **cada** resto ternario r módulo M de E, se toma k≡(r−b)(2ʲ)⁻¹ mod M. La condición binaria ya fija n≡3 mod 4 y la ternaria impone n≡1 mod 3, luego n≡7 mod 12. Los cinco cilindros binarios son disjuntos (sus representantes ya difieren módulo 2³⁹). En cada uno de los doce cilindros ternarios, los destinos que siguen sin certificado por estas cinco palabras son exactamente los que evitan las cinco congruencias n≡b mod 2ʲ, restringidos a n≡7 mod 12. Por ejemplo n≡−1 mod 2¹⁵ evita todas; el teorema chino da infinitos representantes en cada cilindro ternario. Para la pregunta sobre el mínimo coprimo con tres todavía se pueden retirar completos los dos cilindros de la sección anterior.

## Una unidad menor en la segunda división tras cualquier rampa

En cada uno de los diez cilindros ternarios restantes, exactamente la mitad de los candidatos b (densidad natural relativa entre los b≡7 mod 12 del cilindro) se descarta como mínimo por la siguiente regla. Escriba b+1=2ᵗu con u impar y t≥2. Si 3ᵗu≡1 mod 4, una unidad menor explícita es z=(3b−1)/4. El encuentro satisface

    Tᵗ(z) = T^(t+2)(b) = (3ᵗu−1)/4.

En efecto, la [identidad de la segunda división](../revision20261209/DESPUES_DE_LA_RAMPA.md) da un visitante a=(b−1)/2 que tarda t+1 pasos. En E este a es múltiplo de tres, de modo que por sí solo no contradice la minimalidad entre unidades. Pero a es impar y su primera salida es precisamente z. Este z vale 2 mod 3 y satisface 0<z<b para todo b admisible. Esto incluye t=2. Para cada t≥2 la condición elige uno de los dos restos impares de u módulo 4. Dentro de cualquier cilindro ternario y con b≡3 mod 4, el peso de t es 2^(1−t), por coprimalidad de los módulos; la mitad de cada peso satisface la regla. La cola t≥L está en una sola clase binaria, lo cual justifica sumar.

En consecuencia, de la masa original de E queda a lo sumo (74/236)/2=37/236 como posible mínimo después de ambas exclusiones. La parte que sobrevive a estas dos reglas tiene exactamente esa masa relativa y se describe con los diez cilindros y 3ᵗu≡3 mod 4. Sigue pendiente tratar esa salida con una sola división. El argumento usa la identidad conocida para todo t; no requiere un plazo uniforme.

## Cambio de rama después de una división y una nueva salida impar

Sea b=2ᵗu−1, t≥2, con u impar positivo. Para d≥6 múltiplo de seis impongamos 3^(t+1)u≡1 mod 2ᵈ. Esto fuerza 3ᵗu≡3 mod 4. En el paso t+2 el valor es (3^(t+1)u−1)/4; después de d−2 divisiones más se llega a y=(3^(t+1)u−1)/2ᵈ. Puede haber más divisiones después de y. Para que la construcción se aplique basta esa congruencia, sin prescribir paridades posteriores.

Un visitante de y es z=(2y−1)/3. Como 2ᵈ≡1 mod 9, tenemos y≡8 mod 9 y z≡2 mod 3; además z es impar y T(z)=y. Para cada d múltiplo de seis hay un único t con

    2ᵈ < 3(3/2)ᵗ < (3/2)2ᵈ.

En efecto, los términos crecen en razón 3/2 y la igualdad inferior o superior se excluye por factorización única. Desde d=6 se tiene t≥8. La desigualdad inferior da y>b. La superior equivale a 2·3^(t+1)<3·2^(d+t); escrita como z<b exige exactamente

    (3·2^(d+t) − 2·3^(t+1))u > 2·2ᵈ−2.

Así para todo u por encima del umbral explícito se descarta b como mínimo por un visitante menor coprimo con tres. El encuentro ocurre antes del primer descenso: la subida inicial crece, su primera mitad supera b para t≥8, y tras la siguiente salida impar la secuencia de divisiones tiene mínimo y>b.

El primer ejemplo de parámetros es d=6, t=8, u≡11 mod 64 (inverso de 3⁹). En esta fila el umbral ya se cumple para todo u positivo. La construcción existe en cada uno de los diez cilindros restantes: fijar el resto ternario de b fija u módulo la misma potencia de tres, compatible con su clase binaria por coprimalidad. Al crecer d se obtienen longitudes iniciales t sin cota. Esto cubre parte de la salida pendiente incluso si se exige que el encuentro se certifique mientras toda la trayectoria observada sigue por encima del origen.

## Visitantes de tamaño relativo tendente a cero en los diez cilindros

Para cada cilindro ternario restante r mod M hay una sucesión explícita de pares (b,z) con b≡r mod M, b≡7 mod 12 y z≡2 mod 3. Se encuentran mientras la órbita de b sigue por encima de b, y el cociente z/b tiende a cero. La construcción da un origen pequeño incluso si se restringe a las salidas con una sola división antes de la siguiente subida.

Para h≥1 elija d=2·3ʰ y t como en la sección anterior. Tome el menor u≥M·2ᵈ que satisfaga a la vez 3^(t+1)u≡1 mod 2ᵈ y 2ᵗu≡r+1 mod M. El teorema chino da u<2M·2ᵈ. Defina b e y como arriba y ponga

    z+1 = 2ʰ(y+1)/3ʰ.

En efecto, 3^(h+1) divide 2ᵈ−1: para h=0 vale 4−1=3 y cada elevación al cubo añade al menos un factor tres por la identidad A³−1=(A−1)(A²+A+1). También t≥h, pues 3(3/2)ʰ≤2ᵈ. Así 2ᵈ(y+1)=3^(t+1)u+2ᵈ−1 es divisible por 3^(h+1). El cociente (y+1)/3ʰ es un múltiplo positivo de tres. En consecuencia z≡2 mod 3. Desde z las h primeras salidas son impares: en la i-ésima posición, contando la inicial como cero, el valor más uno es 2^(h−i)3ⁱ(y+1)/3ʰ. En i=h se llega a y.

El mismo y>b se alcanza desde b antes de su primer descenso. Además y+1<(3/2)(b+1)+1. Por tanto z/b=O((2/3)ʰ), lo cual garantiza z<b para todo h suficientemente grande. En términos de tamaño, t=d·log_(3/2)(2)+O(1) y log₂ b=t+d+O_M(1). Así z/b=O_M((log b)^(−log₃(3/2))) sobre la sucesión. Los dos controles relevantes son distintos: la congruencia ternaria preserva las h entradas impares hacia atrás y la elección de t mantiene el encuentro cerca de la altura inicial.

Cotejo por iteración directa en el cilindro 187 mod 243 para h de 1 a 5: los t son 8, 29, 90, 275 y 829. Los b tienen 23, 56, 153, 446 y 1324 bits. Todos los z llegan al mismo y que b, son unidades menores y la órbita de b supera el origen en todos los pasos hasta y. El argumento asintótico es para una sucesión en cada cilindro; la cobertura individual del resto sigue pendiente.

## Criterio local en un sitio arbitrario

La [formalización](VicunasUnidadMenor.lean) permite tomar un b fijado de antemano. Sea y=Tʲ(b). Si 3^(h+1) divide y+1 y 2ʰ(y+1)≤3ʰb, existe z positivo menor que b, congruente con 2 módulo tres, que llega a y en h salidas impares. La desigualdad no necesita margen: en la igualdad se obtiene z=b−1. Lean 4.32.2 verifica este enunciado usando la racha construida del laboratorio; los axiomas declarados son propext, Classical.choice y Quot.sound.

Hay por tanto una restricción simultánea sobre altura y divisibilidad a lo largo de la órbita de un posible mínimo b. En todo sitio con v=v₃(y+1)≥1 debe cumplirse 2^(v−1)(y+1)>3^(v−1)b. Basta tomar h=v−1, que maximiza el descuento entre los h del criterio formal. La desigualdad es necesaria en todos esos sitios. La demostración de que alguna vez falla para cada candidato sigue abierta. La selección de los parámetros de la sucesión anterior y su estimación asintótica conservan prueba escrita.

## Contraer exactamente todas las salidas impares entre unidades

Para un positivo y coprimo con tres, R(y) denota el menor origen coprimo con tres que llega a y usando sólo salidas impares (se admiten cero). Se obtiene sin buscar ramas. Escriba y+1=3ᵛk con 3∤k y sea w=2ᵛk−1. Si 3∤w, R(y)=w. Si 3|w, R(y)=3(w+1)/2−1. En el segundo caso v≥1 porque y es unidad. Justificación: para h salidas impares es necesario z+1=2ʰ(y+1)/3ʰ por la identidad del paso impar. Para 0≤h≤v este origen es entero positivo y realiza el recorrido por la fórmula de la racha. Disminuye estrictamente con h; en h<v es siempre 2 mod 3. En h=v puede ser también unidad, caso que el criterio anterior dejaba libre.

Las raíces R(y) son exactamente los positivos con resto 1,4,5 o 7 mod 9. En los restos 2 y 8 existe un predecesor impar coprimo con tres, (2y−1)/3; en el resto 5 el único predecesor impar es múltiplo de tres. Los restos 1,4,7 carecen de predecesor impar. Así, cada cadena de salidas impares entre unidades tiene una sola raíz p y termina en un par e. Toda la cadena comparte tanto el mínimo p como el último valor e: desde el impar x, T(x)+1=3(x+1)/2 reduce en uno la valoración binaria hasta llegar al primer par.

Esto da una dinámica exacta en sólo cuatro restos módulo nueve. Escriba p+1=2ᵗu con u impar, incluido t=0. Defina

    F(p) = R((3ᵗu−1)/2).

En efecto, e=3ᵗu−1 es el último miembro de la cadena y e/2 pertenece a la siguiente. Para cualquier y con raíz p, el recorrido hasta su primera división inclusive entra en la cadena de F(p). Así los iterados de F son las raíces sucesivas observadas sobre la órbita física. La órbita puede entrar en medio de la siguiente cadena; basta que la raíz sea 1, porque esa cadena consta sólo de 1 y 2. Se obtiene una equivalencia: todos los positivos llegan a 1 si y sólo si todo p>1 de esos cuatro restos tiene algún iterado de F estrictamente menor que p. Hacia delante, cada cadena finita se recorre hasta su salida y llegar a 1 da raíz 1. Hacia atrás se usa inducción fuerte sobre p; todo positivo múltiplo de tres entra en las unidades al salir de su primer impar.

Para p par se tiene F(p)≤p/2. Para p impar el primer cociente e/2 ya es raíz, pues vale 1 mod 3. Por tanto los únicos p que requieren demostrar el descenso son las raíces impares, y sólo al dividir un par se puede descubrir una raíz diferente. Esta equivalencia conserva el problema de descenso individual. Cotejo independiente hasta y=20000 en las unidades: retroceder literalmente el único paso impar admisible da la misma raíz que la fórmula; desde y y desde su raíz se obtiene el mismo extremo par. La clasificación y el mapa F tienen prueba escrita; el teorema Lean del apartado anterior certifica el visitante bajo sus propias hipótesis.

## Cuántas ramas llegan a cada raíz y cuál puede ser menor

Sea p una raíz y sean y₀=p,…,yₜ=e los miembros de su cadena, incluido el extremo par, con t=v₂(p+1). Las raíces q con F(q)=p son exactamente

    R(2p), 2y₁, …, 2yₜ.

Toda cadena que entra debe salir de un par cuya mitad sea uno de los yᵢ. Cada par 2yᵢ es extremo de una sola cadena, de raíz R(2yᵢ), y extremos distintos dan raíces distintas. Para i≥1, yᵢ proviene de un impar y vale 2 módulo 3; por eso 2yᵢ ya es raíz, y supera p. Se obtiene grado entrante exacto 1+v₂(p+1), contando el lazo de 1. En cada uno de los cuatro restos de raíz módulo nueve, el grado tiene densidad natural relativa 2^(−g) para cada entero g≥1, porque grado g fija v₂(p+1)=g−1.

Únicamente R(2p) puede ser menor que p. Lo es exactamente para p≡13 o 22 mod 27. En efecto, sin pasos inversos impares el origen es 2p, y con uno es (4p−1)/3≥p. Dos pasos dan (8p−5)/9<p; existen dentro de las unidades si p=9k+4 y 3∤k. La trayectoria física es 8k+3, 12k+5, 18k+8, 9k+4. El último criterio equivale a los dos restos indicados y cualquier paso inverso adicional abarata aún más el origen. Así exactamente un sexto de las raíces tiene una raíz entrante estrictamente menor. Esta fracción cuenta raíces por tamaño, no el tiempo que una trayectoria pasa en ellas.

De los doce cilindros críticos originales, sólo los dos ya eliminados están en esos restos. Los diez restantes tienen resto 16 o 25 mod 27. Para cada miembro de esos diez, todas sus raíces entrantes inmediatas son mayores o iguales que él. Buscar un testigo menor en el mapa F exige allí más de una transición inversa, o avanzar antes hasta otro sitio de la órbita. La [prueba Lean](VicunasUnidadMenor.lean) certifica la trayectoria de tres pasos, la desigualdad estricta y la condición de unidad; la exhaustividad de las entradas usa el argumento escrito de extremos pares.

## Clasificación completa a dos transiciones inversas

Una raíz p tiene un origen menor a distancia una o dos en el mapa F exactamente si p≡13,22 mod 27 o p≡10,91 mod 243. La densidad natural relativa entre raíces sube de 1/6 a 5/27. Ninguno de los diez cilindros pendientes admite esta mejora.

**Por qué alcanza una sola búsqueda por nivel en este cálculo.** Escriba G(p)=R(2p) y suponga G(p)≥p, pues el caso contrario ya está cubierto. Para q que entra en p, todo hijo de q distinto de G(q) supera q≥p. Considere q=2yᵢ con i≥1. Para i≥2, 4yᵢ+1=4·3ⁱ(p+1)/2ⁱ−3 tiene valoración ternaria uno, y aun retrocediendo un impar desde 4yᵢ se supera p. Para i=1 se tiene 4y₁+1=3(2p+1). Si 2p+1=3ᵛk y W=2ᵛk, la fórmula exacta de raíz da G(p)+1≤3W/2, mientras que R(4y₁)+1≥2W. Por tanto sólo G(G(p)) puede aportar un primer origen menor a distancia dos.

**Clasificación de la rama restante.** Si G(p)≥p, su construcción desde 2p usa cero o una entrada impar. Con cero, G(G(p))=R(4p). Hasta tres entradas impares desde 4p dan como mínimo (32p−19)/27≥p para p≥4. Cuatro requerirían 81|4p+1, o sea p≡20 mod 81, incompatible con ser raíz. Con una, G(p)=(4p−1)/3 y 2G(p)+1=(8p+1)/3. Hasta dos entradas más dan como mínimo (32p−23)/27≥p para p≥5. Tres entradas requieren 81|8p+1, equivalente a p=81k+10. El tercer origen es 64k+7<p y es unidad exactamente si k≢2 mod 3. Si ese origen es múltiplo de tres carece de entrada impar y no se gana profundidad adicional. En los dos bordes p=1,4 las cadenas G son respectivamente 1→1→1 y 4→5→10. Esto prueba la clasificación. En 243 residuos hay 108 raíces; 18 ya entran a distancia uno y dos más a distancia dos.

Cotejo independiente: para todas las raíces hasta 100000 se generaron íntegramente sus entradas y las de cada entrada por los extremos pares; la presencia de un origen menor coincidió con las cuatro congruencias. [Lean](VicunasUnidadMenor.lean) certifica el recorrido físico de seis pasos desde 64k+7, la desigualdad y la condición de unidad. La clasificación exhaustiva a profundidad dos conserva prueba escrita.

## Una entrada lateral elimina dos cilindros completos

En la tercera transición inversa, G deja de bastar. Para p=8611, la ruta G comienza por 17222, 34444 y R(68888), todos mayores que p (el último es 45925). En cambio, las raíces 8611 ← 25834 ← 22963 ← 2687 forman una ruta inversa que sí cruza el umbral. La primera entrada 25834 es 2T(p), la rama lateral que llega al segundo sitio de la cadena de p.

De aquí sale una fórmula para todo p impar congruente con 2050 mod 2187. Ponga p=4374k+4237, k≥0. El visitante z=3072k+2975 es coprimo con tres y menor que p. En diez pasos se reúne con p en T(p), mediante cinco salidas impares, una par, dos impares y dos pares. La ley se reconstruye hacia atrás: 2T(p)=3p+1; desde a=(8p+1)/3 dos salidas impares y una par llegan a 3p+1; desde z cinco impares y una par llegan a a. En efecto z+1=32(2a+1)/3⁵. Las tres salidas pares del visitante son exactamente tres transiciones entre cadenas; las raíces de ambos puntos en el encuentro coinciden. [Lean](VicunasUnidadMenor.lean) certifica para todo k la igualdad de los dos sitios y las dos propiedades del origen. Para k=1 resulta z=6047, que pertenece a la cadena de raíz 2687, y el encuentro ocurre en 12917.

Los dos cilindros 2050 y 6424 mod 6561 quedan enteramente descartados como mínimos entre unidades, incluidas sus salidas de rampa con una sola división. En ambos la distancia inversa mínima hasta una raíz menor es exactamente tres por la exclusión anterior a profundidad dos. Quedan ocho de los doce cilindros originales después de las exclusiones completas aquí demostradas. En el período 26244 sobreviven 72 de los 236 residuos ternarios combinados con 7 mod 12. Aplicar además la regla de segunda división deja a lo sumo 36/236=9/59 de la masa relativa original de E. Las demás reglas particulares aún pueden reducir esa cota.

## Límite de emparejar dos cimas durante una bajada por mitades

Al acortar en j salidas impares la rampa de un mismo cofactor, las dos cimas tienen la forma v−1 y 3ʲv−1. Aquí j≥1 y v es impar positivo; si se requieren dos cimas positivas se toma v>1. Supongamos que la cima mayor sólo divide por dos hasta el encuentro. ¿Puede una palabra de paridades fija desde la cima menor dar el mismo sitio en toda una subprogresión infinita de v? Para j≥2 es imposible, con cualquier par de relojes fijos. Para j=1 la única posibilidad es una división, una salida impar y después tantas divisiones como haga la rama mayor tras sus dos primeras. Esta restricción explica por qué iterar la identidad de la segunda división saltándose dos o más impares de la rampa no proporciona por sí solo otra regla.

En efecto, sea d el número de mitades desde la cima mayor, y ℓ la longitud de la palabra desde la otra, con s salidas impares. La igualdad de pendientes en v fuerza 3ˢ/2ˡ=3ʲ/2ᵈ, de donde s=j y ℓ=d. Si las posiciones impares se numeran 0≤i₁<…<iⱼ<d, la igualdad de constantes exige

    3ʲ−1 = Σₖ₌₁ʲ 3^(j−k) 2^iₖ.

El lado izquierdo es par, de modo que i₁≥1 (si fuera cero habría un único sumando impar). Por tanto iₖ≥k y la suma vale al menos 2(3ʲ−2ʲ). Para j≥2 esta cantidad supera 3ʲ−1, pues 3ʲ>2^(j+1) desde j=2. Para j=1 queda 2^i₁=2, que obliga a i₁=1. Con d=2 y v≡3 mod 4 se realiza exactamente el encuentro: v−1 pasa por (v−1)/2 y llega a (3v−1)/4. Una prolongación exige las divisiones adicionales de ambos. El argumento abarca cualquier clase infinita con una misma palabra. Los relojes dependientes de v y los encuentros después de otra subida de la cima mayor siguen abiertos.

Como comprobación positiva en la salida de una sola división, b=32k+11 lleva en cinco pasos a 27k+10<b (salidas O,O,E,O,E). Aquí t=2 y 3ᵗu≡3 mod 4, de modo que esta clase es disjunta de la segunda división que ya se descontó. Si b es unidad también lo es el valor inferior. En cada uno de los ocho cilindros ternarios restantes representa 1/8 de los b≡7 mod 12 por el teorema chino. Sumadas sólo estas reglas explícitas, la masa sin certificado queda a lo sumo en (72/236)(1−1/2−1/8)=27/236 de la masa inicial de E. Ésta es una cuenta de la cobertura de reglas concretas.

## Cuatro cimas que se reúnen después de volver a subir

Para v=256k+147 y j=0,1,2,3, se tiene exactamente T⁸(3ʲv−1)=81k+47. En orden creciente de j, las cuatro palabras son EOEOOOEE, EEEOOOEE, EOEEEEEO y EEEEEEEO. En k=0 se llega desde 146,440,1322,3968 al sitio 47. Al incrementar k en uno, la cima de índice j aumenta en 256·3ʲ; conserva sus ocho paridades y su imagen aumenta en 3ʲ·3^(4−j)=81. [Lean](VicunasUnidadMenor.lean) certifica las cuatro igualdades para todo k.

Para aplicarlo a un candidato b≡7 mod 12, escriba b=2ᵗu−1 con u impar, t≥2. Si v=3^(t−2)u≡147 mod 256, la cima de b es 9v−1. El origen a=(b+1)/4−1 es unidad (vale 1 mod 3), es menor y llega en t−2 pasos a v−1. Ambos caminos se reúnen ocho pasos después de sus respectivas cimas. La palabra desde 9v−1 empieza con una división y otra salida impar. Para t≥10 el encuentro antecede al primer descenso de b: después de la nueva subida el sitio más bajo antes del último impar es (3^(t+1)u−1)/128>b, por 3·(3/2)ᵗ>128; la primera división de la cima también queda por encima de b. Para cada t la condición fija un resto impar de u mod 256 y es compatible con cada cilindro ternario por el teorema chino. Para t≥3 esta familia es disjunta de 11 mod 32 y de la salida con dos divisiones. En cada cilindro representa 1/256 de los b≡7 mod 12 al sumar t≥3 (peso 1/2 para t≥3 y 1/128 dentro de cada t).

**Una restricción para dos palabras arbitrarias.** Para un encuentro uniforme de las cimas v−1 y 3ʲv−1 con j≥2, sea l≥1 el número de salidas impares desde la mayor y H el número de divisiones anteriores a su última salida impar. Necesariamente 2ᴴ>3ʲ+1. La igualdad de pendientes impone igual longitud y l+j impares desde la menor. Sea C la suma de los términos afines de una palabra como en la sección anterior. La igualdad de constantes da C_mayor=C_menor−3^(l+j)+3ˡ. La menor empieza por división, así que C_menor≥2(3^(l+j)−2^(l+j)). En la mayor la posición del impar número i es a lo sumo H+i−1 (i empieza en 1), por lo que C_mayor≤2ᴴ(3ˡ−2ˡ). Al dividir por 3ˡ−2ˡ, resulta

    2ᴴ ≥ 3ʲ+1 + (3ʲ+1−2^(j+1))·2ˡ/(3ˡ−2ˡ) > 3ʲ+1.

Este límite es necesario; la construcción de las cuatro cimas da un caso realizable. No se ha establecido la menor H realizable para j arbitrario.

## Hasta dónde hay que mirar en la cadena para una profundidad dada

Sea p una raíz, yᵢ=(3/2)ⁱ(p+1)−1 el sitio i de su cadena de salidas impares, incluido el extremo par. Para hallar una raíz menor que llegue a la cadena con a lo sumo e transiciones de F, basta buscar un visitante unidad a<p que alcance algún yᵢ con a lo sumo e salidas pares. En efecto, cada salida par cambia de cadena según F (incluidos los posibles lazos); retroceder desde a hasta R(a) sólo antepone impares y R(a)≤a. Escójase la primera entrada física a la cadena. Si i>0, su última salida tuvo que ser par: el único padre impar posible es yᵢ₋₁.

Retrocediendo desde yᵢ, escriba el sitio tras l duplicaciones y h pasos impares inversos como

    2ˡ(3/2)^(i−h)(p+1) − z.

El desplazamiento z empieza en 1, se duplica en E y pasa a (2z+1)/3 en O. En particular 1≤z≤2ˡ aun como racional. Si h≤i, el sitio vale al menos 2ˡp. Para lograr un visitante menor hay que ejecutar más de i impares inversos. Durante los primeros i de ellos el término principal es entero, pues 2ⁱ|p+1 y queda una potencia no negativa de tres. Por tanto z es entero durante ese tramo. Es la referencia de [las rampas de −1](../revision20261209/RAMPAS_SIN_TOPE.md), aplicada aquí a la profundidad del mapa F.

Si i>0, la primera operación es una duplicación y z ya no baja de 2: una operación O legal en el desplazamiento exige z≡1 mod 3, luego z≥4. Reduce z por un factor a lo sumo 3/4. Por ello una condición necesaria es 2≤2ᵉ(3/4)ⁱ. Para e≤4 se obtiene algo más preciso al seguir la referencia: antes del primer O los únicos z legales son 4 y 16. Desde 4 se llega a 3 y ninguna duplicación restaura la condición para otro O; desde 16 se llega a 11, y ya se han gastado cuatro duplicaciones. Así **basta examinar i=0 y 1**, por larga que sea la cadena de p.

También hay un fin uniforme para cada búsqueda. Cuando h alcanza i+s con 2ᵉ(2/3)ˢ<1, el sitio ya es menor que p por la fórmula y z≥1. Un padre múltiplo de tres se descarta porque todos sus antepasados son múltiplos de tres. Para e=3 sirve s=6, y para e=4 sirve s=7. Estos topes cubren todos los testigos, aunque se permita cualquier cantidad de pasos físicos.

**Clasificación exacta en los diez cilindros.** Con tres transiciones los únicos destinos cubiertos son 2050 y 6424 mod 6561; esto completa la exclusión a profundidad tres en los ocho restantes. Con cuatro se suman exactamente 4075 y 6262 mod 6561, ambas dentro de 187 mod 243. Allí se cubren 2 de sus 27 subclases, para todo tamaño. Los otros siete cilindros siguen sin entradas menores en los primeros cuatro niveles. La palabra inversa para las dos nuevas subclases desde T(p) es EEOOEOOOEOOO (E duplica, O toma el padre impar). Cotejo independiente del certificado por sustitución en la palabra: para p=4075 y 12823 da visitantes estrictamente menores; el mismo recorrido se traslada a los siguientes representantes con período 26244.

El [verificador de progresiones afines](cotejar_profundidad_cuatro.py), con `--profundidad 3` o `4`, propaga simultáneamente el primer representante y el incremento de cada sitio. Comprueba la unidad del padre por el resto módulo nueve. En cada comparación con p exige que la desigualdad en la primera semilla se conserve por las pendientes en toda la progresión. La prueba del límite de profundidad es escrita y la clasificación de los residuos es un conteo entero exacto.

## En los ocho cilindros es indispensable poder avanzar por la órbita

Para cada uno de los ocho cilindros que quedaron tras las exclusiones completas hay un destino p para el que **ninguna unidad positiva menor entra en su cadena inicial**, cualquiera que sea la profundidad inversa permitida. Todos los ejemplos llegan a 1. La tabla da el primer encuentro físico con cualquier unidad a<p a relojes sin tope. La columna de divisiones desde p cuenta las transiciones entre cadenas hasta el primer sitio alcanzado.

| Resto y módulo | p | Paso desde p | Divisiones | Encuentro | a | Paso desde a |
|---|---:|---:|---:|---:|---:|---:|
|187 mod 243|187|7|3|119|79|1|
|106 mod 729|3751|11|4|4007|2671|1|
|151 mod 729|3067|13|5|2458|2458|0|
|313 mod 729|13435|8|3|12754|12754|0|
|556 mod 729|5659|10|3|12089|4775|5|
|1321 mod 2187|40687|14|5|48881|32587|1|
|1366 mod 2187|34171|8|3|32437|32437|0|
|2095 mod 2187|2095|13|5|1679|1679|0|

El [cotejo](cotejar_primera_rama_con_menor.py) recorre las unidades por tamaño conservando la unión íntegra de sus órbitas. Un nuevo tramo que alcanza un sitio conocido queda cerrado hasta el ciclo 1,2. El tope operativo produce error si se alcanza, sin certificar entonces la ausencia de visitantes. Se verificó con `--limite-pasos 1000 --destinos 187 3751 3067 13435 5659 40687 34171 2095`. Un segundo cálculo recorrió por separado cada origen menor hasta el ciclo y minimizó el índice de intersección en la trayectoria del destino. La conclusión sobre cada cilindro es un contraejemplo a cubrirlo entero desde su primera cadena, sin extrapolar el primer reloj a los restantes miembros.

En el cilindro 2095 mod 2187 hay además **infinitos destinos convergentes** sin entrada menor a profundidad e para cada e fijo. Para e≥1 tome H=max(2,3e), D=max(8,6e+1) en las [ventanas sin menores](VENTANAS_SIN_MENORES.md), con la referencia 737902/6385. En la cadena inicial, cualquier encuentro con a<p y a lo sumo e salidas pares admite un testigo en j≤H desde p y h≤D desde a: la desigualdad 2≤2ᵉ(3/4)ʲ da j≤3e para j>0 y se puede cortar la búsqueda inversa tras j+2e+1 impares, pues 2ᵉ(2/3)^(2e+1)<1. El visitante truncado sigue siendo una unidad si el origen lo era, y el total de pasos es a lo sumo 6e+1. Para j=0 vale directamente la segunda cota. La construcción de la ventana fija suficientes cifras para imponer p≡737902/6385≡2095 mod 2187 y p≡−1 mod 4, y termina en una potencia de dos. Esto excluye todo ese presupuesto en la primera cadena para infinitos tamaños. La tabla da por separado ejemplos físicos sin entrada a profundidad alguna.
