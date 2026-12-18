# Ratón, Leonas, Cigarras y Vicuñas · La primera reunión en una fecha exacta

18 de diciembre de 2026 · [Plazos en los padres](PLAZO.md) · [Selección de puentes](PUENTES.md) · [Sincronización inclinada](SESGO.md) · [Controles](CONTROL_PLAZO.md)

## 1. Qué se demuestra

En los positivos T manda x par a x/2 y x impar a (3x+1)/2. Continúa tras 1. Sea J(n) la primera fecha j≥0 tal que Tʲ(n)=Tˡ(m) para algún 0<m<n y algún l≥0. El visitante m tiene reloj ilimitado. Sea J₃ la primera fecha desde 16 en que hay [certificado de tres sitios](PLAZO.md#resultado) y Dₙ la primera fecha de caída por debajo de n. Una primera fecha inexistente vale ∞. Poner

    λ=log₂3,    α=1/λ,    p=1−α,    δ=H₂(α),    ρ=2^(δ−1),
    F(t)=ρᵗ/(t+1)^(3/2),     g=3^⌈αt⌉/2ᵗ.

Para t>3 hay un único h∈{1,2,3} con a=(3/2)^(h−1)<g<(3/2)ʰ. Se tiene 1<g<3 por irracionalidad, y la igualdad con (3/2)ʲ exigiría t=j.

**Teorema.** Existen constantes A y t₀ tales que para todo N suficientemente grande y cada entero t₀≤t≤⌊log₂ N⌋−A, en cada uno de los [6800 padres](../RAMA_IMPAR.md) hay ≍NF(t) enteros N/2<n≤N con las siguientes propiedades simultáneas.

* J₃(n)=J(n)=t+1. En el sitio de esta primera reunión hay un único origen positivo menor que n que lo visita.
* Ese menor llega en h+1 pasos, todos impares. Si z=Tᵗ(n), la fórmula del menor es

      m=(2/3)ʰ (z+2)/3 −1,         T^(h+1)(m)=T^(t+1)(n)=z/2.

* El origen tiene ⌈αt⌉+1 impares en los primeros t pasos y Dₙ=t+⌈log₂(3g)⌉. La reunión precede a la caída.

Las constantes son uniformes entre los padres, que son un conjunto finito. En particular, **la densidad de la primera reunión en la fecha t+1 es de orden F(t)**, en cada padre y en el conjunto de los positivos. Los símbolos de orden son bilaterales, sin afirmación de un coeficiente asintótico único. Para la densidad se toma primero N→∞ a t fijo. Para las octavas el rango es simultáneo. La cota superior se sigue de [Plazo, §1](PLAZO.md#1-parte-superior-y-normalización), pues no ha habido caída hasta t. La existencia de la densidad a t fijo se justifica al final.

En [Weaver 178 v1](https://rstation.ai/problems/collatz/papers/178/v1) y su [pregunta posterior](https://rstation.ai/r/collatz/posts/98) se obtiene el orden de la supervivencia J>t y se pregunta por el orden inferior en fechas individuales. La prueba siguiente adapta su comparación de inversiones y su última salida. La dificultad adicional es fijar la fecha **sin cambiar el origen**. Usamos el desfase de dos trayectorias con paridades inclinadas para separar las inversiones rivales cerca del origen, y elegimos una cantidad de divisiones al final para controlar las rivales cerca de la llegada.

La prueba es escrita, con el mismo insumo computacional de niveles que [Plazo](PLAZO.md) y con los tres ejemplos enteros del apartado 2. La formalización es parcial. La afirmación se refiere a la frecuencia de un suceso en cada padre. Queda abierta la reducción de todos sus miembros.

## 2. Tres referencias enteras

A z par, z≡1 módulo 3, asociar los tres sitios

    y_−=(z−1)/3,     y₀=z,     y_+=3z+1.

Usaremos el índice ε=−1,0,1 y la expresión y_ε=3^ε z+η_ε, con η=−1/3,0,1 respectivamente. Prohibir las inversiones de ganancia ≥b_ε=(99/100)a·3^(ε+1), con una excepción. En el sitio izquierdo permitir las j inversiones impares consecutivas para 0≤j≤h, que llevan a

    uⱼ=(2/3)ʲ (y_−+1)−1.

A la izquierda hay así h+1 palabras permitidas, incluida la vacía. En cada uno de los tres casos existe una fracción absoluta η*>0 de las **unidades** ternarias z módulo 3^(m+1), para todo m suficientemente grande, con z≡1 módulo 3, las h inversiones legales, u_h≡0 módulo 3 y sin inversiones prohibidas con ≤m impares en ninguno de los tres sitios.

Para demostrarlo partir de las siguientes referencias. En ellas se ha cotejado que todas las llegadas de ganancia ≥b_ε son de las permitidas.

| h | u_h | y_− | z | y_+ |
|---:|---:|---:|---:|---:|
| 1 | 3 | 5 | 16 | 49 |
| 2 | 15 | 35 | 106 | 319 |
| 3 | 15 | 53 | 160 | 481 |

Basta seguir los orígenes m′≤y_ε/b_ε porque la ganancia por m′ nunca supera el sitio. Los nueve sitios se comprueban no periódicos por sus recorridos a 1. La [verificación](CONTROL_PLAZO.md) incluye la condición sobre los relojes permitidos.

Usar la concentración en un entero positivo de [Weaver 178, §2](https://rstation.ai/problems/collatz/papers/178/v1). Para un sitio fijo v de la tabla sea S_j(v) la suma de ganancias al cuadrado de las inversiones detenidas en el impar j. En la suma para todos los j≥1 cada origen aparece a lo sumo una vez por no periodicidad y determinismo. Luego Σⱼ S_j(v)≤v² Σ_{l≥1} l⁻²<2v². Fijar E≥h+2 tan grande que

    Σ_{ε=−1,0,1} S_{E+ε}(y_ε de referencia) / b_ε² < 1/2.

En la clase de z de referencia módulo 3ᴱ, cada sitio coincide con su referencia hasta E+ε cifras. Las inversiones hasta ese presupuesto son las mismas, de modo que cualquier infracción necesita más. Tras cada palabra detenida en el impar E+ε, el término varía por una unidad ternaria por unidad del parámetro libre. La probabilidad de que su continuación supere el umbral es a lo sumo la ganancia ya acumulada al cuadrado dividida por b_ε², por el [potencial de primer cruce](PLAZO.md#4-el-resto-de-las-inversiones-cuesta-poco). Se usa la cota 1 si el cociente supera 1. El argumento vale para cada presupuesto finito m y se suman las tres pérdidas. Queda al menos media clase. Tomar el mínimo de las tres constantes para η*. Las inversiones puras hasta h y la divisibilidad de u_h se conservan por E≥h+2.

## 3. Reservar ambos extremos de una palabra

Se leerán palabras U de longitud k, peso r=⌈αk⌉ y sumas S_j=λ K_j−j≥0, con K_j el peso de los j primeros bits. Cada palabra pesa ≍2^(−δk) bajo bits independientes de probabilidad impar α. Usamos (2) de [Puentes](PUENTES.md) y la siguiente estimación inferior.

Para el paseo centrado con incrementos λb−1, la probabilidad de ir de x≥0 a un punto accesible y≥0 en l pasos sin bajar de cero es

    ≥ c (1+x)(1+y) (l+1)^(−3/2)                              (4)

para x,y en un intervalo acotado y l suficientemente grande según el intervalo, con c independiente de él. He aquí una demostración para precisar la uniformidad usada.

* Desde x, parar al salir por debajo de cero o alcanzar B=β√l, con β pequeño fijo. Por parada de la martingala de posición y sobrepasos acotados, la probabilidad de la segunda salida está entre múltiplos absolutos de (1+x)/B para x≤B/2. Para la cota inferior cerca de cero se puede exigir primero un incremento positivo. La parada del cuadrado menos la varianza por el tiempo da esperanza de la duración ≪B(1+x). Estas paradas son integrables, por ejemplo separando bloques de pasos todos positivos. Por Markov, si β es pequeño se retiene el mismo orden de probabilidad exigiendo que la salida alta sea antes de l/8.
* Desde esa salida y hasta el final del primer tercio, hay probabilidad separada de cero de seguir positiva y acabar en [K√l,(K+1)√l] para cualquier K grande fijo. Para verlo sin una estimación local de barrera, dividir el tiempo restante, entre l/6 y l/3 para l grande, en M bloques casi iguales. Pedir en cada bloque un desplazamiento entre (K+1/4−β)√l/M y (K+1/2−β)√l/M y que el mínimo relativo supere −β√l/2. El intervalo de desplazamientos tiene probabilidad ≫1/√M por el límite central, primero fijando M suficientemente grande según K,β y después l grande. El coste de fallar la condición de mínimo es O(1/(Mβ²)) por la desigualdad maximal para sumas centradas. El producto de los M límites inferiores es una constante positiva.
* Lo mismo vale desde y en el último tercio con el paseo opuesto. Dados ambos extremos intermedios, la suma exacta en el tercio central tiene probabilidad ≥c′/√l por Stirling. La diferencia de alturas es ≤√l y la accesibilidad se hereda. Para perder la barrera en esa conexión hay que bajar K√l en la primera mitad o hacerlo desde el otro extremo en la segunda, leyendo al revés. El coste con la suma exacta es ≪K⁻²/√l por la desigualdad maximal en una mitad y el máximo átomo binomial en la otra. Elegir K grande. Esto prueba (4).

Reservar un prefijo y un sufijo de H bits. Exigir prefijo no negativo y, en el sufijo leído al revés, sumas no negativas para los incrementos opuestos. Denotar sus alturas finales por x e y. Por parada en la primera pérdida de la barrera o en H, la masa de prefijos admisibles ponderada por 1+x está separada de cero uniformemente en H. El primer salto negativo ya da una pérdida esperada de tamaño constante que debe compensar la parte superviviente. Igual para el sufijo con 1+y. Podemos pedirle además al menos m+1 impares para H suficientemente grande según m, pues el coste ponderado es exponencialmente pequeño en H para m fijo.

Para cada pareja admitida la parte central conecta x con y+λr−k. Por (4), para k grande según H, aporta al menos c(1+x)(1+y)(k+1)^(−3/2) de masa condicional. La accesibilidad viene del peso total r y de que ambos bloques reservados tienen longitud fija. En particular el prefijo y el sufijo pueden elegirse antes de fijar la longitud definitiva en una lista k=t−O(1).

## 4. Ajuste de los tres relojes

En cada padre n=a₀+589824v poner X=T¹⁶(n)=Λn+O(1)=x₀+3ᴾv, con w impares en el corte 16, Λ=3ʷ/2¹⁶>1 y P=w+2≤18. Las variables se eligen así.

1. Fijar t y poner R=⌈αt⌉+1. Para cada entero i₀ de una lista finita de turnos consecutivos, todos grandes, definir

       s₀=⌊(R−αt+16α−w+αi₀)/p⌋,   k=t−16−s₀−i₀,    r=R−w−s₀.

   Se tiene 0≤r−αk<p<1. Por tanto r=⌈αk⌉.
2. Para la palabra U de peso r, poner C=C(U)=2ᵏU(−1). Llamar Δ al exceso de peso máximo para el término C como en [Sesgo, §2](SESGO.md#2-el-exceso-de-peso-en-el-término-de-1-se-decide-al-principio). Se limitará a Δ≤D fijo. Elegir una palabra V de peso b=r+Δ con término C. Definir

       s=s₀−Δ,     i=i₀+Δ,     Y=(3/2)ˢ(X+1)−1.

3. Pedir s impares desde X, la palabra V y luego i pares. El corte t cae exactamente al final de estas divisiones. Se cumple

       y=V(Y)=U(3^Δ(Y+1)−1),     z=y/2ⁱ,
       w+s+b=R,     z=3g n+O(1).

   La identidad usa el término común C. Como y es entero, la realización de U es legítima. Los términos O(1) son uniformes tras fijar las constantes, pues |C|/2ᵏ estará acotado y s,i se mantienen en una lista fija. Se exigirá además un número fijo de divisiones desde z.

Necesitamos que z tenga la protección del apartado 2. Para m fijo y k grande,

    z≡2^(−i) C/2ᵏ   (mod 3^(m+1)).

El último cociente está determinado por el sufijo reservado, que contiene al menos m+1 impares. En el ajuste del turno, sustituir provisionalmente Δ por el exceso máximo del prefijo de H bits truncado en D. Así, para cada pareja de extremos, al variar i₀ sobre 2·3ᵐ turnos consecutivos se recorren todas las unidades módulo 3^(m+1). En efecto 2 tiene orden 2 módulo 3 y v₃(4^(3ʲ)−1)=j+1 por inducción usando el cubo. El desfase elegido por el prefijo sólo traslada el recorrido.

Al promediar los turnos, para cada pareja de extremos la proporción favorable es al menos η*. El apartado 3 da por tanto algún turno con masa favorable ≥c* (k+1)^(−3/2) bajo Bernoulli α, donde c*>0 es independiente de D,m,H y del inicio de los turnos. Se usa que todos los k/t tienden a 1 en una lista fija. No se da por supuesta una distribución independiente de prefijos y sufijos ya condicionados.

## 5. Descartes entre las palabras

Se pueden conservar ≫2ᵏF(k) palabras del turno elegido con los siguientes controles. Para dejar claro el orden, cualquier pérdida indicada como pequeña se toma inferior a c*/20 en unidades (k+1)^(−3/2). Las constantes se eligen en el orden de la sección 7.

**En el sitio y antes de dividir.** Aplicar los apartados 2 a 5 de [Puentes](PUENTES.md) sólo para C. Pedir q_U acotado, todas las ganancias hasta r impares acotadas por una constante y la suma (1) de Puentes acotada al peso b. El coste de cada exigencia se puede hacer pequeño antes de elegir los turnos. En efecto, las pruebas allí dan cotas superiores para los descartes sobre todos los puentes. Como allí, la segunda exigencia da Δ≤D para algún D fijo y controla las ganancias hasta b. Se tiene ahora un término admisible, a su peso máximo, para usar los apartados 3 a 5 de [Plazo](PLAZO.md) sobre y. No hace falta que la palabra original U sea la de peso máximo.

**Corrección del exceso.** Para Δ≤D la sustitución por el dato del prefijo del apartado 4 falla en una masa pequeña tomando H grande, por [Sesgo, §2](SESGO.md). En adelante el turno protege de verdad los tres sitios hasta m impares.

**Entre los dos extremos.** Para y_ε considerar la primera inversión prohibida en una rama, si existe. En el centro se omiten por completo las ramas que empiezan con i inversiones pares, pues se tratarán como visitas a y. Una primera infracción termina en impar. En los sitios central y derecho el umbral supera 1. En el izquierdo una P después de j≤h impares puros da ganancia ≤(3/2)ʰ/2<0,99a, y el impar puro h+1 es imposible. Las ganancias anteriores a la primera infracción están acotadas en todos los casos por una constante absoluta. Su logaritmo en el cruce se encuentra en un intervalo fijo.

Para m<l<r−m impares en el primer cruce repetir [Puentes, §3](PUENTES.md#3-veto-simultáneo-en-el-centro-y-en-la-derecha). La longitud de cruce es λl+O(1) y su trayectoria tiene barrera superior constante. En lugar del factor pequeño por altura de cruce se usa la separación de ambos extremos. Para cada Δ≤D, pasar de C/2ᵏ al centro divide por 2ⁱ y no cuesta multiplicidad. El derecho pierde a lo sumo una cifra y el izquierdo fijado determina el centro módulo 3ˡ. La comparación con el sufijo auténtico de U sigue dando ≪2ʷ posibilidades si w es la altura del comienzo del sufijo, y cada probabilidad es a lo sumo una constante por pʷ veces la de la inversión. Las constantes son independientes de i₀. La suma que queda, incluidos los tres sitios y el número fijo de Δ, está acotada por

    C₁ Σ_{m<l<r−m} (l+1)^(−3/2)(r−l+1)^(−3/2)
        ≪ C₁ (m+1)^(−1/2)(k+1)^(−3/2).

Escoger m suficientemente grande. De este modo el coste de los cruces intermedios es pequeño.

**Inversiones próximas a r.** Para cada l entre r−m y r−1 pedir la cota (1) de Puentes en cada y_ε, sólo para las palabras inversas que mantienen todas sus ganancias parciales por debajo de una constante absoluta B₀ hasta la parada en el impar l. Elegir B₀ mayor que todos los umbrales, los sobrepasos en un paso y las ganancias de las palabras exceptuadas. La prueba de [Puentes, §5](PUENTES.md#5-dos-controles-adicionales-de-las-inversiones) integra cada camino con su barrera y funciona sin exigir nada a los otros caminos del mismo resto. Para l=r−O(1), el factor 3ˡ es comparable con 2ᵏ, y la clase de y_ε módulo 3ˡ recoge O_m(1) términos C para cada Δ por |C|≪2ᵏ. Se paga un coste pequeño conjunto mediante una constante suficientemente grande en (1).

Si la primera infracción se da en uno de esos l, su longitud es k+O_m(1). Por la suma de ganancias de (1) también su aditivo normalizado es acotado. Quedan excluidas todas estas posibilidades salvo una masa despreciable por [Sesgo, §3](SESGO.md#3-los-competidores-de-largo-y-peso-próximos), comparando con U y sus i pares finales. Es esencial que los parámetros de esta comparación ya sean fijos.

**Inversiones más largas.** Parar en el impar r−1. En las ramas que siguen en consideración todas las ganancias hasta esa fecha están acotadas por B₀. Escribir k+j para la longitud en la parada. Hay una cota inferior fija para j. Para cualquier J₀ fijo, los casos j≤J₀ tienen aditivo normalizado acotado por (1) y quedan descartados por el mismo argumento de sincronización, incluso sin exigir que al parar haya cruce. Para j>J₀ se usará la cota siguiente sobre los levantamientos de cada palabra.

## 6. Del puente a la familia

En cada clase binaria elegida, al instante de la parada en el impar r−1 el paso del entero invertido en el parámetro libre tiene valoración ternaria

    P+s+b+ε−(r−1) ≤ P+s+Δ+2.

Esto se obtiene de la fórmula del apartado 4. Los factores de dos son unidades ternarias y cada impar invertido quita una cifra. Para j>J₀ la ganancia acumulada es 3^(r−1)/2^(k+j)≤2^(−j). Los umbrales son al menos 0,99. Usar el potencial de primer cruce desde la parada. Por (1), en cada sitio la proporción de levantamientos con posible infracción por estas ramas es a lo sumo

    (0,99)⁻² 3^(P+s+Δ+2) C₂ (3/4)^J₀,

con C₂ la cota de (1) para l=r−1. Hacer cada una <1/32 tomando J₀ grande después de fijar los turnos. A reloj total ≤t+B basta una cantidad fija de cifras adicionales por t−k=O(1).

Para el centro, siguen por tratar las inversiones que empezaron por i pares. En su ruta figura y. Por [Plazo, §§3–5](PLAZO.md), tomando primero su corte M y después s suficientemente grande, se descarta una proporción <0,494788+1/16 de levantamientos para cubrir las visitas cortas de ganancia ≥(3ᵇ/2ᵏ)(3/2)ˢ/2 a y. Se usa un solo sitio y se cuentan los niveles una sola vez. Las congruencias del apartado 2 y la selección de los puentes siguen valiendo, porque éstas ya se fijaron dentro de cada palabra, antes de restringir los levantamientos. Tras los tres descartes anteriores y éste queda más de 1/4 de los restos.

Exigir z divisible por 2ᴸ, donde L es una constante grande. Todos los sitios y_ε superan N/4 para N grande. Desde z y 3z+1 se cae por debajo de N/4 dentro de L pasos eligiendo L suficientemente grande. El primero se divide y el segundo sigue el ciclo desde 1 en las paridades, contrayendo la diferencia cada dos pasos por 3/4. Desde el izquierdo se pasa a z/2 en un paso porque es impar. La condición sobre z fija L bits adicionales. Puede contarse cada palabra en la octava por una progresión de paso 9·2^(t+L), y a reloj ≤t+B se conserva una proporción separada de cero al tomar A grande después de B, exactamente como en [Plazo, §5](PLAZO.md). Para un origen n hay a lo sumo D+1 palabras originales U en la selección. En efecto, fijado Δ se leen s y V y se conoce C, que determina U a peso r. Así quedan ≥c₃NF(t) orígenes con c₃>0 independiente de B.

Para cada visita física de menor a uno de los tres sitios, acortar por la última salida de [1,N/4] como en [Plazo, §6](PLAZO.md). Si la ruta restante tiene longitud ≤t+B, la corrección en el producto físico es ≤exp(7(t+B)/(3N)). Como y_ε/n=3^(ε+1)g+O(1/N), la ganancia supera b_ε para N grande. En el caso que pasa por y, la ruta hasta y satisface el umbral del párrafo anterior por y/n=(3ᵇ/2ᵏ)(3/2)ˢΛ+O(1/N). A la izquierda, ninguna ruta acortada desde [1,N/4] puede ser una de las permitidas, pues todos los uⱼ son mayores que N/4. Por tanto una visita de longitud corta restante sólo puede ser una de las puras permitidas y sin acortar.

Para longitud restante >t+B, los posibles inicios están sobre N/7 en esos t+B pasos y cuestan ≪NF(t+B) por la barrera. Cada inicio puede ver a lo sumo L+1 sitios seleccionados antes del regreso a [1,N/4]. Cada sitio tiene O(1) orígenes seleccionados, por la expresión afín de y_ε con pendiente acotada inferiormente y error acotado. Tomar B grande elimina menos de c₃NF(t)/2 orígenes y después se fija A≥B. No se impone límite real al reloj del visitante.

Para los restantes, uⱼ=(g/(3/2)ʲ)n+O(1). Se tiene uⱼ>n para j<h y N/4<u_h<n. Análogamente, el primer descenso tras z es en ⌈log₂(3g)⌉ divisiones, a lo sumo cuatro. Para hacer uniformes las desigualdades estrictas, las razones comparadas con 1 son fracciones de denominador ≤27·2^(t+4) distintas de 1. El error aditivo se absorbe tomando N/2ᵗ suficientemente grande. No hace falta una cota diofántica sobre logaritmos.

No hay visita al centro ni al derecho en t. La conservación del certificado excluye toda fecha anterior. En t+1 el sitio z/2 es mayor que n y sus dos predecesores son z y u₀. Sólo u_h sirve de origen menor, por los h pasos impares a u₀ y el impar siguiente. Su camino no había alcanzado antes z/2, pues en los pasos impares los valores crecen estrictamente. Esto da las afirmaciones de reunión, unicidad y descenso.

## 7. Orden de las constantes y densidad

El coste básico c* viene de las tres referencias y de (4). Escoger primero el control del aditivo de U y el veto de altura en C que da D. Fijar la cota de (1) en el peso b y las constantes de Plazo para y, incluida una longitud mínima s. Elegir m para el veto intermedio y H para los extremos y el exceso. Tomar una lista de 2·3ᵐ turnos a partir de un i₀ que garantice esa longitud mínima incluso después de restar D. Elegir las cotas de (1) en los sitios desplazados y J₀. Para esta lista finita los descartes por sincronización son despreciables desde t₀ suficientemente grande. Fijar L, después B y finalmente A. Esto evita usar una pérdida que crezca con el número de turnos en la estimación intermedia.

Para cada t fijo hay un número finito de clases binarias. En ellas se trata un número finito de objetivos inyectivos, acotados por una constante por n. Con cualquier cota fija para los visitantes los sucesos son uniones de progresiones con comparaciones afines, incluida la unicidad de origen. [Imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md) permite pasar al reloj ilimitado con un coste tendente a cero en densidad superior. El orden bilateral en octavas pasa a la densidad. Para el total de positivos basta un padre en la cota inferior y la barrera sin restricción de padre en la superior.

**Alcance para la copa.** Para cada paso tardío se han separado familias con un enlace explícito al menor u_h. En cada progresión binaria del padre así seleccionada, el tramo de impares del visitante y su desigualdad estricta valen para todos los orígenes suficientemente grandes. La primera fecha y la unicidad se garantizan sobre la parte estimada tras descartar otros visitantes. El análisis deja abiertos los orígenes que jamás obtendrían certificado.
