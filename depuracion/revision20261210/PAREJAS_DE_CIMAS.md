# Las cimas se reúnen por parejas

Usamos el atajo positivo T y las cimas 3ⁱv−1 de un cofactor impar v. Medimos el reloj desde cada cima. Un encuentro uniforme es una igualdad de sitios válida en toda una progresión infinita con las mismas palabras de paridad. La igualdad de pendientes obliga a relojes iguales y a que la cima menor haga tantas salidas impares adicionales como factores tres las separan. Véanse las [cuatro cimas certificadas](MINIMO_UNIDAD_EN_EL_ESCALON.md#cuatro-cimas-que-se-reúnen-después-de-volver-a-subir).

Cuando w≡3 mod 4, las cimas w−1 y 3w−1 tienen el mismo sitio x=(3w−1)/4 tras dos pasos (EO y EE). Esto empareja índices consecutivos en toda la escalera de cofactores, salvo el borde si se corta en un índice finito. Los sitios de dos parejas consecutivas están ligados por x↦9x+2, porque aumentar w a 9w lleva (3w−1)/4 a (27w−1)/4. Para r parejas de distancia, la transformación es x↦9ʳx+(9ʳ−1)/4. En consecuencia, estudiar el empalme de parejas enteras equivale a comparar estas dos trayectorias a partir del sitio del segundo paso. Para r=1 el primer reloj posible desde las parejas es seis, y la condición exacta a ese reloj es x≡46 mod 64. Desde las cimas son ocho pasos. Por ejemplo 110 y 992 llegan a 47 en seis pasos.

## Una simetría del conteo a cualquier reloj fijo

Para d≥2 y W impar módulo 2ᵈ, sea J(W) la máxima distancia j a una cima inferior con encuentro uniforme al paso d; se admite j=0. Se elige un representante de W divisible por 3ᵈ y se comparan W−1 y W/3ʲ−1. Cada palabra empieza por E, luego j≤d−1 por el balance de impares. La elección del representante no cambia la respuesta: trasladarlo por 3ᵈ2ᵈ mantiene las paridades y traslada las dos imágenes en cantidades iguales exactamente cuando los pesos difieren en j. Esta definición describe rampas suficientemente largas para disponer de las cimas comparadas.

Para W≡3 mod 4, J(W) es par y J(3W)=J(W)+1. En efecto, ambas cimas superiores ya están juntas al segundo paso. Todos los candidatos de la primera se reencuentran también con la segunda, a distancia una unidad mayor, y recíprocamente al retirar ese primer índice. Si el índice inferior extremo para W estuviera a distancia impar, su cofactor sería 1 mod 4 y compartiría desde el segundo paso el sitio de la cima inmediatamente inferior. Esto prolongaría el máximo. Se puede tomar el representante con tantos factores tres como se requiera para este argumento. La multiplicación por tres empareja biyectivamente los restos 3 y 1 mod 4. En particular, a cada d el número de clases con máximo 2r coincide exactamente con el de máximo 2r+1.

El [cotejo reproducible](cotejar_parejas_de_cimas.py) aplica el mapa con enteros, compara sitios y pesos, y por separado clasifica x frente a 9x+2. Con `--relojes 2 3 4 5 6 7 8 12`, hasta d=7 sólo hay máximos 0 y 1. A d=8 hay 63,63,1,1 clases para máximos 0,1,2,3 entre 128 restos impares. A d=12 hay 958,958,66,66 entre 2048. La enumeración de x usa una sola vuelta módulo 2^(d−2); la afinidad por palabra explica por qué es exhaustiva. Los x físicos valen 2 mod 3, condición compatible con cada resto binario.

## Una clase que sobrevive a cualquier plazo prescrito

Si W≡−1 mod 2ᵈ, la cima W−1 tiene la palabra E seguida de d−1 salidas impares (el modelo es −2→−1→−1). Ninguna cima menor, que también empieza por E, puede hacer más impares en ese plazo. Así J(W)=0. Para cualquier t≥d se puede imponer W=3ᵗu en esa clase y b=2ᵗu−1 en cualquiera de los ocho cilindros críticos, por coprimalidad. No hay certificado uniforme por acortamiento de la rampa dentro de ese plazo. Otras ramas y los relojes adaptados a la semilla siguen disponibles. La simetría y esta obstrucción tienen prueba escrita; la formalización Lean previa cubre la identidad positiva de las cuatro cimas.

## Una regla que puede volver a aplicarse tras intercambiar los dos caminos

Para la pareja física (x,9x+2), suponga x+2=2^(L+1)u con u impar positivo y L≥3. En L+3 pasos sucede exactamente una de estas dos cosas:

- Si 3ᴸu≡1 mod 4, ambas trayectorias llegan a (3ᴸu−1)/4.
- Si 3ᴸu≡3 mod 4, la pareja **ordenada por el origen inicial** termina en (9P+2,P), con P=(3^(L−1)u−1)/4. Se puede repetir el análisis desde P. Para 3≤L≤7 siempre P<x. Para L≥8 se tiene P>x, pues (3^(L−1)−2^(L+3))u+7>0. Por eso la repetición no da por sí misma una inducción decreciente.

Demostración. El primer x se divide y da L pasos impares hasta 3ᴸu−1. El segundo comienza en 16(9·2^(L−3)u−1), hace cuatro divisiones y L−3 pasos impares hasta 3^(L−1)u−1. Se llega a estas dos cimas al mismo reloj L+1. Llamemos V=3^(L−1)u. Desde 3V−1 y V−1, si V≡3 mod 4 ambos caminos se encuentran en (3V−1)/4 mediante EE y EO. Si V≡1 mod 4 hacen EO y EE, respectivamente, y llegan a (9V−1)/4 y (V−1)/4. Ésta es la misma relación inicial con el orden intercambiado. En particular, las ramas de 782 y 7040 dan 992 y 110 tras seis pasos y se reúnen en 47 seis pasos después.

**Masa exacta de esta regla repetida.** Usamos densidad natural en x positivo, también válida fijando x≡2 mod 3. Para cada L≥3 cada salida ocupa una clase módulo 2^(L+3); sumar sobre L da 1/32 para reunión directa y 1/32 para retorno. En una clase de retorno, al incrementar x en su módulo, P aumenta en 3^(L−1), un número impar. Por tanto toda restricción binaria futura sobre P tiene exactamente el mismo peso relativo que sobre un entero inicial. Con una clase ternaria fijada, el incremento conserva paridad impar al multiplicar el módulo por tres. Para n retornos seguidos y una reunión, el peso es (1/32)^(n+1). Las sumas sobre L en cada etapa se justifican truncando: la cola L≥K exige x+2≡0 mod 2^(K+1) en la variable de esa etapa. La cola de secuencias con al menos n retornos tiene masa (1/32)^n. Así la densidad total cuya reunión certifica este procedimiento es exactamente 1/31. La salida por un valor sin el prefijo requerido permite otros encuentros que este cálculo deja fuera. La prueba de la regla y de su masa es escrita.

## El retorno se invierte en base tres y se predice en base dos

Restrinjamos el retorno a sitios físicos x≡2 mod 3. Dado su presunto sucesor P≡2 mod 3, factorice 4P+1=3ᵏu con 3∤u. Hay un predecesor físico exactamente si k≥2 y u≡(−1)ᵏ mod 3. En ese caso es único: x=2^(k+2)u−2 y L=k+1. En efecto, x+2≡1 mod 3 obliga a que u sea unidad y determina su resto. Recíprocamente u es impar y 3ᵏu=4P+1 fuerza la salida de intercambio. Hasta 100000, reconstruir el predecesor de cada retorno y recalcular el sucesor de cada predecesor recupera el sitio y la longitud. Un ejemplo de cuatro retornos físicos consecutivos es 1469198→206606→29054→13790→2909.

Un itinerario prescrito de m retornos hacia atrás, con exponentes k₁,…,kₘ≥2, selecciona exactamente una clase módulo 3^(1+Σkᵢ). Para un solo k, se impone 4P+1≡(−1)ᵏ3ᵏ mod 3^(k+1). Al sumar 3^(k+1) a P, el predecesor sube en 3·2^(k+4), coprimo con tres después de dividir por tres. Así todas las próximas cifras ternarias pueden fijarse sin pérdida, por inducción. Para n retornos hacia delante de exponentes dados h₁,…,hₙ, se fija una clase módulo 2^Σ(hᵢ+4) por la subida impar del parámetro descrita antes. Todo itinerario finito especificado a ambos lados se realiza en una progresión infinita por el teorema chino. Sumando los pesos, la densidad natural relativa de sitios físicos con al menos m retornos pasados y n futuros es (1/6)^m(1/32)^n, pues Σ_{k≥2}3^(−k)=1/6. Las colas a profundidad fija se acotan truncando cada exponente en su serie geométrica.

### Cuánto puede durar una racha creciente de longitud L=8

El primer retorno creciente tiene k=7, L=8. En este párrafo se repite ese mismo tipo. Si A(x)=139x+3862, la fórmula del retorno equivale a

    A(P) = 2187·A(x)/2048.

La cantidad exacta de retornos consecutivos de este tipo hacia delante es ⌊v₂(A(x))/11⌋. En efecto, 2048|A(x) equivale a la clase que habilita el retorno: 139(x+2)=A(x)−7·512 fuerza v₂(x+2)=9, y 2187(x+2)/512≡1 mod 4 al sustituir la misma congruencia. Cada retorno consume exactamente once factores dos. Hacia atrás la cantidad es ⌊(v₃(A(x))−1)/7⌋. Todo sitio físico tiene 3|A(x); la identidad 4A(x)=139(4x+1)+7·2187 muestra que 3⁸|A(x) equivale a v₃(4x+1)=7 con cofactor 2 mod 3. Cada inversión consume siete factores tres. Las dos longitudes son finitas para x positivo y pueden prescribirse simultáneamente con valores arbitrarios: se fijan valoraciones exactas de A(x) en los dos primos, usando que 139 es unidad en ambos.

Por tanto existen bloques crecientes tan largos como se quiera, y toda racha de longitud constante L=8 termina al consumir su reserva binaria. El caso de longitudes variables sigue abierto.

## Reloj de cualquier bloque de longitudes variables

Sea w=(k₁,…,kₙ), n≥1, kᵢ=Lᵢ−1≥2, un bloque prescrito de intercambios. Use X=x+2 y un paso Y=P+2. La regla de retorno es

    2^(k+4)Y = 3ᵏ X + 7·2^(k+2).

Para X entero físico (X>2, X≡1 mod 3), la integridad de Y basta: obliga a X=2^(k+2)u, con u impar y 3ᵏu≡1 mod 4. Además Y≥4 y Y≡1 mod 3. Escriba K=Σkᵢ, D=2^(K+4n), a=3ᴷ. El bloque compuesto tiene forma Y=(aX+c)/D. Partiendo de c=0 y denominador d=1, cada letra actualiza c a 3ᵏc+7·2^(k+2)d y d a 2^(k+4)d. La integridad del último cociente asegura la de cada paso: reduciendo el numerador total módulo el primer denominador queda el numerador del primer paso multiplicado por una potencia impar de tres. Se cancela y se procede por inducción sobre el sufijo.

Ponga A=(a−D)X+c. El bloque es admisible exactamente cuando D|A. Tras ejecutarlo, su nuevo A vale aA/D. Por ello, si A≠0, el número de repeticiones consecutivas **completas** de w antes del primer fallo es

    ⌊v₂(|A|)/(K+4n)⌋.

La siguiente repetición puede admitir un prefijo propio. Si A=0, el bloque entero vuelve al mismo sitio físico, y necesariamente D>a y X=c/(D−a). A la inversa, basta comprobar que ese cociente es entero físico para que exista el ciclo. Así queda excluido para todo origen positivo un itinerario eventualmente periódico cuyo bloque repetido tenga a>D. Más generalmente, un itinerario infinito eventualmente periódico tendría que ser periódico desde el origen, porque el retorno tiene un único predecesor físico. La monotonía del tamaño dentro del bloque es irrelevante para esta prueba.

Un ciclo de n intercambios daría un ciclo no trivial de T: en S=K+4n pasos las dos trayectorias físicas vuelven a sus sitios iniciales si n es par y los intercambian si n es impar. Por tanto el período mínimo de T es a lo sumo S o 2S respectivamente. Los sitios iniciales de un intercambio superan 2. La condición D>a da (3/2)ᴷ<16ⁿ, luego K<7n y S<11n. Esta relación permite transferir al retorno cualquier cota inferior expresada en pasos del atajo T. Los exponentes de itinerarios infinitos aperiódicos siguen sin controlar.

Como control autónomo, el [verificador](cotejar_bloques_de_retorno.py) enumera **todos** los bloques de n≤4 compatibles con D>a, sin tope sobre el origen. Los máximos K respectivos son 6,13,20,27. Entre 5,55,680,8855 palabras ordenadas respectivamente ninguna da punto fijo físico. Con `--periodo-maximo 4 --limite 200000 --palabra 2 7` también se contrasta el reloj exacto con la regla paso a paso en todos los sitios físicos hasta el límite y en clases construidas para admitir una, dos y cinco repeticiones. La fórmula general y la transferencia de períodos tienen prueba escrita.

## Un retorno aperiódico infinito exigiría dos componentes divergentes distintas

Considérese un itinerario infinito de intercambios desde una pareja física (x,9x+2). Si los sitios menores pₙ se repiten, hay un ciclo del retorno. Si no se repiten, ambas trayectorias de T tienden a infinito y nunca se encuentran, ni siquiera a relojes distintos. La conclusión distingue dos componentes por la equivalencia de compartir algún sitio futuro.

El hecho aritmético que excluye un encuentro desfasado es uniforme en d. Si Tᵈ(p)=9p+2 o Tᵈ(9p+2)=p, entonces p<3^(d+1). Para d=0 las dos ecuaciones son imposibles. Para d>0 escriba B=2ᵈ, C=3ᵈ y B·Tᵈ(n)=an+c con a=3ˢ≤C y 0≤c≤C−B por el lema aditivo del laboratorio. En la primera orientación, (9B−a)p=c−2B. El coeficiente es un entero no nulo por paridad y por ello p≤|c−2B|≤max(C,2B)<3C. En la otra, (B−9a)p=2a+c≤3C−B; el coeficiente es positivo para toda solución. [Lean 4.32.2](VicunasDesfaseDelRetorno.lean) verifica ambas orientaciones para todo d y p; la lista de axiomas es propext, Classical.choice y Quot.sound. Cotejo independiente para 1≤d≤12: en cada resto de p módulo 2ᵈ se resolvió la ecuación lineal de cada orientación, lo que también comprueba soluciones fuera del primer período.

En efecto, si hay encuentro Tⁱ(x)=Tʲ(9x+2), entonces d=|i−j| queda fijo para todo el futuro. En cada instante común posterior a max(i,j), avanzar d pasos desde uno de los dos valores da el otro. En los extremos de los intercambios los valores son precisamente pₙ y 9pₙ+2 en algún orden. Todos los pₙ posteriores quedarían por debajo de 3^(d+1). La infinitud de sitios distintos lo impide. Además los extremos de ambas trayectorias se vuelven arbitrariamente grandes; si cualquiera de las órbitas repitiera algún valor, quedaría finalmente periódica y acotada. Cada órbita es así inyectiva y supera definitivamente cualquier techo finito.

En particular, aun si existiese una sola componente divergente, ésta no bastaría para realizar un itinerario infinito aperiódico de intercambio. Sigue pendiente excluir la existencia de dos componentes de este tipo. Un itinerario finito también puede terminar al salir del dominio de la regla de intercambio; la dicotomía anterior sólo clasifica itinerarios infinitos.

## Dos restricciones globales en un itinerario aperiódico

Sea Xᵢ=pᵢ+2, con X₀ fijo, y Kₙ=k₁+⋯+kₙ. Ponga Q₀=1 y Qₙ=(3/2)^Kₙ/16ⁿ. Para cualquier prefijo válido, incluso finito, la recurrencia Xᵢ=(Qᵢ/Qᵢ₋₁)Xᵢ₋₁+7/4 da la identidad exacta

    Xₙ/Qₙ = X₀ + (7/4) Σᵢ₌₁ⁿ 1/Qᵢ.

**Crecimiento que debe acumular la palabra.** Si los retornos son infinitos y aperiódicos, ambos caminos de T son inyectivos por el argumento anterior. Cada pᵢ pertenece a uno de los dos caminos en un reloj estrictamente creciente. La [sumabilidad de Perdices](../perdices20261007/COLISIONES.md) implica Σ1/Xᵢ<∞, sumando por separado ambos caminos. Por otra parte, (Xᵢ/Qᵢ)/(Xᵢ₋₁/Qᵢ₋₁)=1/(1−7/(4Xᵢ)). El producto converge a un valor finito positivo porque Xᵢ≥4 y la suma de los recíprocos converge. La identidad anterior da por tanto

    Σₙ≥₁ 16ⁿ(2/3)^Kₙ < ∞.

En particular Kₙ−n log_(3/2)(16) debe tender a +∞, y la suma anterior exige además una velocidad global: por ejemplo Kₙ−n log_(3/2)(16)≤log_(3/2)(n) en todos los n suficientemente grandes sería imposible por comparación con la serie armónica. La conclusión usa la ley determinista de la órbita; no supone independencia de longitudes. La pendiente crítica es un límite necesario y por sí sola no es suficiente.

**Coste de repetir una palabra desde un sitio dado.** Suponga que se efectúa ww desde X, donde w tiene n letras y peso K. Si el primer bloque no fija X, se cumple

    16ⁿ(4/3)^K ≤ X + 7n/4.

En efecto, D² divide al entero no nulo A=(3ᴷ−D)X+c del reloj de bloques, con D=16ⁿ2ᴷ. Sea H=16ⁿ3ᴷ. Tanto 3ᴷ como D valen a lo sumo H. Al desarrollar c hay n sumandos: cada uno es 7/4 veces un producto de denominadores del prefijo (incluida la letra actual) y pendientes del sufijo. Ese producto es ≤H pues 2^(k+4) y 3ᵏ son ambos ≤16·3ᵏ. De ahí D²≤|A|≤H(X+7n/4), como se quería. Ya que K≥2n, cada cuadrado no periódico exige (256/9)ⁿ≤X+7n/4. Para un origen fijo sólo finitas longitudes n pueden encabezar una doble copia, aun permitiendo una palabra diferente para cada n. Esto deja disponibles itinerarios aperiódicos sin esos prefijos.

El [cotejo entero y racional](cotejar_bloques_de_retorno.py) reconstruye la identidad de Q y verifica el coste en clases con dos y cinco repeticiones. Para w=(2,7), el menor sitio físico inicial que admite ww es x=30484940558, obtenido resolviendo A≡0 mod D² junto con X≡1 mod 3. Los extremos tras cada copia son 4577904398 y 687461033. La convergencia de la serie infinita y la desigualdad general tienen prueba escrita.

## Presupuesto cuantitativo de la serie y relación entre los dos límites

Con las hipótesis del itinerario infinito aperiódico, sea p el sitio menor inicial, X₀=p+2 y δₙ el resto de n módulo dos. En el instante común después de n intercambios, denotemos por R y R′ los valores físicos de las trayectorias iniciadas en p y en 9p+2, respectivamente, divididos cada uno por su producto 3^(número de impares)/2^(número de pasos). Si Fₙ=X₀+(7/4)Σᵢ₌₁ⁿ1/Qᵢ, entonces en cada prefijo

    R  = Fₙ − (2−2δₙ/9)/Qₙ,
    R′ = 9Fₙ − (16+2δₙ)/Qₙ.

En un intercambio de exponente k, la trayectoria que comienza en el sitio menor hace k+2 salidas impares; la otra hace k−2. Ambas dan k+4 pasos y se invierte el orden. Por eso los dos productos tras n intercambios son 9^δₙ Qₙ y 9^(−δₙ) Qₙ, respectivamente. Sustituir los sitios finales y la identidad de Xₙ da las dos fórmulas. La cota de Pandas se refiere al producto corrector R/p, no a una frecuencia máxima de pasos impares.

Al ser ambas trayectorias inyectivas, Qₙ→∞ y [Pandas](../revision20261209/PANDAS_FUGA.md) da ξ(p)<19p/16 para el límite de R. En consecuencia ξ(9p+2)=9ξ(p) y se obtiene un presupuesto uniforme en todo reinicio físico del itinerario:

    Σₙ≥₁ 16ⁿ(2/3)^Kₙ = (4/7)(ξ(p)−p−2) < (3p−32)/28.

Por ejemplo, el número de prefijos con 3^Kₙ≤2^(Kₙ+4n) es estrictamente menor que (3p−32)/28, pues cada uno gasta al menos una unidad del presupuesto. Si se ha observado un prefijo físico cuya suma racional ya alcanza el umbral, ese prefijo no admite continuación infinita aperiódica por intercambios. El denominador y la cota requieren la cobertura y el certificado consignados en Pandas. El [verificador](cotejar_bloques_de_retorno.py) contrasta ambas identidades finitas contando por separado las salidas impares de las dos trayectorias físicas.

## Un sitio inicial para una palabra infinita prescrita

Para una sucesión arbitraria k₁,k₂,…≥2, sea Dₙ=2^(Kₙ+4n), aₙ=3^Kₙ y cₙ el término entero de su bloque prefijo. El menor representante positivo Xₙ* de las dos congruencias

    Xₙ* ≡ −cₙ aₙ⁻¹ mod Dₙ,     Xₙ* ≡ 1 mod 3

determina si toda la sucesión es realizable en un mismo sitio físico. Estos representantes son crecientes en sentido amplio: las clases son anidadas y cada nuevo representante difiere del anterior en un múltiplo no negativo de 3Dₙ. La sucesión tiene un origen positivo si y sólo si Xₙ* se estabiliza en algún entero X>2. En ese caso x=X−2 es el único sitio físico que la realiza. En efecto, un origen existente acota los menores representantes, y cuando 3Dₙ>X debe coincidir con ellos. Recíprocamente, la estabilización proporciona un origen para todos los prefijos, por la equivalencia de integridad del bloque. La unicidad sigue de que Dₙ crece sin cota. Esto separa construir un entero para cada prefijo de construir un solo entero para la palabra infinita. Sigue pendiente decidir la estabilización para las palabras aperiódicas que satisfacen el presupuesto de Pandas.
