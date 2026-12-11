# Vicuñas. Los exponentes visitantes llenan el interior de un intervalo

Para m=8ᵇu−5 y 3≤e≤3b, sea Vᵦ el [conjunto de grupos visitantes antes del primer descenso](RADIO_DE_EXPONENTES.md). Si Vᵦ no está vacío, llamamos Lᵦ y Uᵦ al menor y mayor exponente que visita. Para toda η>0, al tender b a infinito, con densidad en u que tiende a uno,

    todo entero e con Lᵦ+η√b ≤ e ≤ Uᵦ−η√b pertenece a Vᵦ.

El intervalo es vacío si faltan extremos o si se invierten las desigualdades. Equivalentemente, la máxima profundidad de un hueco, medida como la menor de sus distancias a los dos extremos, dividida por √b tiende a cero en probabilidad. El número de exponentes ausentes entre los extremos es o(√b) en probabilidad y en todas las medias de potencia después de normalizar. Los extremos tienen escala √b alrededor de b y sus leyes conjuntas reescaladas forman una familia ajustada. Queda determinar su distribución límite y si es única.

## Un plazo casi determinista para el descenso

Usamos el tiempo adicional contado desde t=3b, el atajo T y las densidades naturales en la progresión completa. Sean δ=ln 2−(ln 3)/2, H=⌊b ln(9/8)/δ⌋ y w=⌈b^(2/3)⌉. El primer descenso D del candidato cumple

    P(|D−t−H|>w) ≤ C b exp(−c b^(1/3)).

En los primeros t pasos ninguna pendiente de prefijo baja de uno. En el paso adicional j la pendiente relativa a la semilla es (9/8)ᵇ3^(Sⱼ)/2ʲ, donde Sⱼ es la cuenta de impares en j bits justos. Para cada b y j fijos, la comparación física coincide en densidad con la de pendientes, ya que la igualdad de una potencia de tres y otra positiva de dos es imposible. Si el cruce ocurre en algún j<H−w, entonces Sⱼ−j/2≤−(δ/ln 3)(w−1). Se aplica Hoeffding y se suman O(b) fechas. Si el descenso es posterior a H+w se usa la desviación opuesta en esa sola fecha. Los posibles relojes no equilibrados de los visitantes se retiran a b fijo por la [reducción ya demostrada](CUENCAS_Y_VECINOS.md).

## Probabilidad de fusionar en una ventana temporal estrecha

Las coordenadas iniciales en el corte tienen forma 3ᵃu+v, con a el peso acumulado y v=−1 en los grupos o v=−5 en el candidato. Congele los pasos de cada coordenada y aplíquelos sólo a v. En todas las fechas j el intercepto resultante Zⱼ satisface E√|Zⱼ|≤C, por la [contracción de Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md). Hasta H+3w, para todos los grupos y el candidato simultáneamente, sus módulos son ≤b⁸ salvo un suceso O(b^(−2)): se suman O(b²) aplicaciones de Markov. Llamemos a esta condición el control de los interceptos. En cualquier pareja con nivel k (diferencia absoluta de pesos), su aditivo canónico d cumple entonces |d|/3ᵏ≤2b⁸. Cuando k=0 la distancia física es ≤2b⁸.

Fije una fecha temprana h₀≤H/3 y elija una pareja usando sólo el residuo de u módulo 2^h₀. Se permite que el par elegido cambie con b. Uniformemente en esa elección, la probabilidad de que su primera fusión, desde el corte, se produzca entre H−3w y H+3w **y** rija el control de los interceptos tiende a cero. Vale la misma cota condicional en cada clase temprana para la intersección con el control futuro en los puntos que se indican. El coste total de perder el control se paga luego en la población original.

Para probarlo, considere fechas H−s con s=4w,8w,16w,… hasta la mayor de estas escalas que cabe después de h₀. Para un estado ya fundido antes de la ventana, la probabilidad buscada es cero. En los demás se distinguen dos posibilidades con un parámetro A>0 fijo.

* Si el nivel k>A√s, para fusionar antes de H+3w hay que llegar al nivel cero en menos de 2s pasos físicos. Por reflexión y Hoeffding su probabilidad es ≤2exp(−A²/4), cualquiera que sea d.
* Si k≤A√s y |d|/3ᵏ≤2b⁸, entonces ln(2+|d|)≤A√s ln 3+O(ln b)=o(s), uniformemente para s≥4w. Por la [cota positiva bajo el umbral](CIGARRAS_DISTANCIAS_CRECENTES.md#la-frontera-exponencial-en-d) hay probabilidad ≥c(A)>0 de fundir en los s/2 pasos siguientes, en toda clase que realice el estado. Para s≥8w esa fusión precede a H−3w.

En la última escala s=4w usamos la cota uno. Al remontar una escala, un mayorante z para la probabilidad en la escala siguiente se reemplaza por max(2 exp(−A²/4),(1−c(A))z). En el segundo caso se condiciona al estado después de s/2 pasos y se cuentan sólo los caminos que aún están vivos y cumplen el control en las escalas necesarias. Un estado que infrinja el control no contribuye a esa intersección. En el primero se acota directamente todo el suceso hasta el final. Tras J escalas el mayorante es max(2 exp(−A²/4),(1−c(A))ᴶ). Como J→∞, y luego se puede hacer crecer A, queda probada la afirmación. Esta prueba evita sumar una probabilidad de error fija en cada escala.

## Orden de las cuentas y llenado del interior

Fije η y una tolerancia de probabilidad arbitraria. Por la [cola del radio exterior](RADIO_DE_EXPONENTES.md), elija R fijo para que, salvo esa tolerancia, todos los visitantes estén en |e−b|≤R√b. Elegimos como fecha temprana h₀ una potencia de dos entre τb/2 y τb con τ>0 pequeño. En esa fecha queremos que todas las cuentas adicionales del intervalo, centradas en h₀/2, tengan módulo <η√b/4. Divida los exponentes en O(1+R/√τ) bloques de largo ≤√h₀+1. Por la [cota maximal](RADIO_DE_EXPONENTES.md#máxima-desviación-de-una-familia-en-un-intervalo-de-exponentes), la probabilidad de fallar es ≤C(1+R/√τ)exp(−cη²/τ). Elija τ para que sea menor que la tolerancia y que h₀≤H/3. Con ello, en h₀, dos exponentes separados por al menos η√b siguen teniendo sus pesos en el orden inicial estricto (el menor exponente lleva más impares).

En h₀ los tramos de grupos consecutivos que ya tienen el mismo sitio y el mismo peso son O(1) en esperanza en ese intervalo, para R,τ fijos. Elija M fijo tan grande que, por Markov, salvo la tolerancia haya a lo sumo M tramos. Elija sus representantes usando sólo el residuo en h₀ y añada el candidato a la lista. Tras h₀ todos los miembros de cada tramo comparten exactamente cada paso y cada cuenta.

Para cada uno de los a lo sumo M representantes, la probabilidad de fusionar por primera vez con el candidato en [H−3w,H+3w] y cumplir el control de interceptos tiende a cero, uniformemente en la selección temprana. Un representante que estaba ya en el mismo estado que el candidato en h₀ queda fusionado desde entonces. Junto con |D−t−H|≤w, la propiedad anterior garantiza que cualquier grupo que visite antes de D ya comparte estado con el candidato en H−3w. Si un miembro del tramo visitó antes de h₀, esa fusión persiste en h₀ y alcanza entonces también a su representante.

Para toda pareja de representantes, observe desde h₀ la **primera igualdad de pesos**, si ocurre antes de H−3w. Allí la distancia es ≤2b⁸ bajo el control de interceptos. Condicionando al instante de esa igualdad y a su clase binaria, la probabilidad de seguir sin fusión w pasos después es O((1+√ln b)/√w), por Cigarras. Para aplicar la cota se exige sólo |d|≤2b⁸ en el instante observado; después se puede quitar el control. Se suman a lo sumo (M+1)² errores que tienden a cero.

Ahora tome dos grupos extremos que visitan y un exponente intermedio que dista al menos η√b de ambos. En h₀ su peso está estrictamente entre los otros dos. En H−3w los pesos de los extremos son iguales. En algún paso entre esas fechas el peso intermedio tuvo que igualar el de al menos un extremo: una diferencia entera entre dos cuentas cambia en −1,0 o 1 por paso. Para esa pareja la primera igualdad da fusión como máximo w pasos después. En H−2w ambas órbitas siguen fundidas y ambos extremos ya siguen al candidato. Como H−2w<D−t, el grupo intermedio visita antes del descenso. Este razonamiento vale a la vez para todos los representantes, incluso cuando los extremos se eligen conociendo qué grupos visitaron.

Los únicos errores que persisten al crecer b fueron las tolerancias arbitrarias de elegir R, τ y M. La proporción de huecos normalizada por √b tiende a cero en probabilidad. Queda dominada por el doble del radio exterior normalizado más 1/√b, que tiene momentos uniformes de todos los órdenes por la cola gaussiana anterior. De ahí la convergencia en todas las medias de potencia. A escala finita puede haber huecos reales. Para b=12 y u≡14 módulo 2³⁴, en densidad uno dentro de la clase, D=70 y Vᵦ={4,5,8,9}; faltan 6 y 7 entre los extremos. El control por las órbitas positivas reproduce la lista antes de pasar al límite en b.

[Cotejo de orden y fusiones con enteros positivos](cotejar_intervalo_visitantes.py) · [Evidencia](evidencia_intervalo_visitantes.txt). La concentración temporal en una ventana decreciente y la selección de tramos tienen prueba escrita; Lean comprueba el paso discreto de cruce y los lemas indicados en [Cigarras](CigarrasOrdenCola.lean).
