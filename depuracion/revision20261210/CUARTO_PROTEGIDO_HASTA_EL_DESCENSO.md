# Vicuñas. Primer visitante absoluto y exclusión del trío hasta cualquier descenso admisible

En las familias de Weaver, el cuarto vecino m−4 es el primer y único menor que visita el camino de m hasta el sitio J=34+20k, k≥0, inclusive. El teorema publicado admite todos los orígenes positivos y cualquier reloj de llegada. Al identificar sus palabras con las rampas del laboratorio, k≥1 pertenece al sector 3 con longitud inicial **t=8 fija**. El caso k=0 pertenece al sector 7 con t=10. Por tanto las fechas absolutas J ya se sabían no acotadas a t=8. La pregunta local aún abierta exige que sea t la que crezca sin cota. [Weaver, 179, teorema principal y §2](https://rstation.ai/problems/collatz/papers/179/v1). [Cinco progresiones locales y criterio para otras longitudes](PRIMER_VISITANTE_ABSOLUTO.md).

Además, tras ese primer encuentro se puede imponer **cada fecha aritméticamente posible del primer descenso**, manteniendo fuera a m−1,m−2,m−3 hasta ella. En detalle, para cada ancla de Weaver, k≥0 y entero n≥0, sean

    R=22+13k,       J=34+20k,       D=⌈(R+n)log₂3⌉.

Hay densidad positiva de semillas m de la clase inicial correspondiente con las siguientes propiedades. Hasta J el único menor que visita es m−4 y su primer encuentro es en J, a igual paso. Tanto m como m−4 descienden por primera vez en D. Ninguno de los otros tres vecinos visita ningún sitio de m antes de D, aun con reloj propio ilimitado. Si d_{B,k} es la densidad natural de la familia publicada para el ancla B, la subfamilia construida tiene densidad d_{B,k} 2^(−(D−J)). Es mayor que 0,12068·2^(−D). La garantía de exclusividad respecto de **todos** los menores llega hasta J; la exclusión posterior se refiere al trío. Todas las densidades de esta nota se toman con k y n fijos antes del límite en la ventana física.

## Identificar los sectores y comparar los signos

Weaver prescribe m=x+4 y dos trayectorias de entrada. Las palabras superiores, leídas en orden directo, empiezan por ocho impares y los bits 010 cuando k≥1. Su residuo inicial es 767 módulo 2048. Para k=0 son diez impares y 011, con residuo 7167 módulo 8192. Escribiendo m=2ᵗu−1 con u impar, se obtiene 3^(t−2)u≡3 o 7 módulo ocho respectivamente. El criterio para recuperar el residuo es 3ˢm+B_w≡0 módulo 2ʲ, donde 2ʲTʲ(m)=3ˢm+B_w.

Para estudiar a los tres vecinos use las anclas racionales firmadas del §2 de Weaver. El modelo del menor x es p=−B/A, con A=3¹³−2²⁰=545747. El de m es p+4. Las vueltas de veinte pasos de las dos palabras publicadas fijan respectivamente p y p+4, y sus colas de 34 pasos las mandan al mismo Q_*<−1. En las tres trayectorias intermedias se evalúan las ramas afines determinadas por los bits del entero físico. Ambas ramas z↦z/2 y z↦(3z+1)/2 conservan positividad. Basta, pues, probar que su modelo ya es positivo en J.

Para k≥1 el primer bucle físico de x comparte veinte bits de su semilla binaria con p. Los tres vecinos comparten esos bits con p+1,p+2,p+3, cada uno en su propia clase. Así se pueden obtener sus primeros veinte pasos usando el numerador módulo dos y el denominador impar A. Con B=3967519 los tres entran en el valor positivo 12046/A en el paso 15. Con B=4114975 entran en 263800/A en el paso 20. Desde entonces permanecen positivos para cualquier lista posterior de ramas físicas, incluso si ya no coinciden con las paridades del racional firmado.

Para k=0 se congelan las ramas de los tres vecinos en la clase de 34 bits de la cola. Las imágenes afines en el modelo firmado en J=34 son iguales entre los tres: 86196691891645/36624461201408 con el primer B y 68121201556861/36624461201408 con el segundo. Los dos números son positivos. En el sitio de encuentro, las imágenes de los extremos son, respectivamente, −133550075316803/36624461201408 y −151625565651587/36624461201408 según el ancla. Los datos de los extremos proceden de Weaver y los signos interiores se cotejan aquí por dos evaluaciones enteras.

## Prescribir el primer descenso

Imponga, desde el sitio común, n pasos impares y luego D−J−n divisiones por dos. El último número es positivo, pues 3ᴿ>2ᴶ y 3/2>1. La pendiente en el sitio J es g=3ᴿ/2ᴶ. La continuación la lleva primero a g(3/2)ⁿ y después la divide por dos hasta su primer cruce por debajo de uno. Las ganancias anteriores al encuentro son estrictamente mayores que uno en cada prefijo no vacío de las palabras publicadas. Por tanto, para las semillas suficientemente grandes de la clase, el primer descenso físico ocurre en D para ambas: los aditivos son constantes al fijar la palabra. Recíprocamente, si un primer descenso ocurre tras n nuevos impares mediante un último paso par, su pendiente final debe ser <1 y la anterior ≥1 en la ley de densidad a palabra fija. Esto fuerza D=⌈(R+n)log₂3⌉. Así se cubre toda fecha permitida por la cuenta de impares.

En las evaluaciones firmadas posteriores a J, el extremo superior parte de Q_*<−1. Mientras se aplican los n pasos impares sigue siendo <−1. Las divisiones finales lo mantienen estrictamente negativo. Los tres modelos vecinos permanecen estrictamente positivos. Si uno de ellos coincidiera con el extremo a igual paso y peso, las funciones afines de la semilla tendrían la misma pendiente y el mismo valor físico, luego coincidirían en el ancla. Los signos opuestos lo excluyen. Esto sirve a cada sitio de la continuación, incluido D. Hasta J rige el resultado absoluto externo.

Para los tres desplazamientos fijos, una visita con reloj o peso distinto tiene densidad cero a plazo fijo del candidato, aunque el reloj del visitante no tenga tope. Se descartan primero los relojes tardíos por imagen pequeña; entre los restantes la desigualdad de pendientes deja a lo sumo una semilla por pareja de palabras. [Lema local de relojes](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso). Por último, el teorema B.1 de Weaver da paridades futuras justas a cada longitud fija en la familia seleccionada. Nuestra única palabra de longitud D−J retiene exactamente la fracción 2^(−(D−J)) en densidad. Para n=0 Weaver ya cuenta el descenso más temprano en ambas órbitas. La separación de signos permite conservar la exclusión del trío durante todo el tramo añadido y escoger n. [Weaver, §7 y apéndice B](https://rstation.ai/problems/collatz/papers/179/v1).

## Frecuencia de las fechas tardías con el trío excluido

Fijados B y k, recorra las fechas D=⌈(R+n)log₂3⌉ cuando n→∞. Ponga l=D−J, a=ln2/ln3 y ρ=exp(H(a))/2, donde H es la entropía binaria en nats. En la medida de densidad dentro de la familia protegida X_{B,k}+4,

    P(primer descenso en D y ningún vecino del trío llega antes de D)
            ≍_{B,k} ρˡ/(l+1)^(3/2).

En particular, entre los miembros con primer descenso en una de esas fechas tardías, una fracción separada de cero mantiene fuera al trío durante toda la excursión. La única continuación de la sección anterior ya daba existencia para cada fecha. Para el orden de la frecuencia se cuentan muchas continuaciones. La estimación de Weaver 178 sobre el primer visitante absoluto antes de una fecha sirve de antecedente del exponente de barrera; en este suceso la primera visita ya ocurrió en J. [Weaver, 178, teorema 1 y §2](https://rstation.ai/problems/collatz/papers/178/v1).

**Un puente de alturas.** Lea los bits con probabilidad impar a. Sus ganancias logarítmicas X=ln(3/2) o −ln2 tienen media cero. Para el paseo Sⱼ y cualquier altura inicial u≥0, la probabilidad de permanecer no negativa hasta j es ≤C(1+u)/√(j+1). En efecto, pare en la primera bajada bajo cero, cuyo sobrepaso es acotado. Por parada a tiempo acotado la esperanza de (u+Sⱼ) en supervivencia es ≤u+C. La supervivencia y Sⱼ≥√j son sucesos crecientes en los bits independientes, luego están positivamente asociados. La probabilidad del segundo queda separada de cero por el límite central. El mismo razonamiento se aplica al paseo de incrementos opuestos.

Para un punto final v≥0 accesible en j pasos, la probabilidad de ir de u a v sin hacerse negativa es entonces ≤C(1+u)(1+v)/(j+1)^(3/2). Divida en tres tramos de longitudes comparables. La supervivencia en el primero cuesta ≤C(1+u)/√j y, leída a la inversa desde v, en el último cuesta ≤C(1+v)/√j. Estos tramos son independientes. Una vez fijados, el tramo central requiere un valor exacto de la binomial, de masa ≤C/√j. Los casos j≤2 se absorben en C.

Desde cero hasta un v accesible en [0,ln2] también hay cota inferior c/(j+1)^(3/2). La probabilidad de ese valor final es ≥c/√(j+1) por Stirling, pues el peso está a distancia acotada de aj. Entre palabras de ese peso, al menos una de cada j rotaciones, contando multiplicidades, mantiene no negativos todos sus prefijos: gire tras el mínimo de las sumas parciales. En ese puente no negativo se tiene además

    E[Σᵢ₌₀ʲ⁻¹ exp(−Sᵢ) | Sⱼ=v, mínimo ≥0] ≤ C₀

uniformemente en j y v del intervalo. A fecha i y en altura y≥0, los dos tramos del puente tienen probabilidad conjunta ≤C(1+y)²/[(i+1)^(3/2)(j−i+1)^(3/2)], ya que v es acotado. Las alturas posibles distan ln3; al multiplicar por exp(−y), la suma en y es uniformemente finita. La suma en i es O((j+1)^(−3/2)), dividiendo a ambos lados de j/2. La cota inferior del puente permite condicionar.

**Aplicación a las tres vecinas.** Fije un número h de impares iniciales en la continuación tal que (|Q_*|−1)(3/2)ʰ>2C₀. Es una constante independiente de n. Reserve e mitades al final escogiendo e de modo que

    1 ≤ (3ⁿ/2ˡ)·2ᵉ/(3/2)ʰ < 2.

Para k fijo, e permanece acotado cuando n varía, y para n grande quedan j=l−h−e pasos con n−h impares. El logaritmo de su ganancia final pertenece a [0,ln2]. Imponga un puente no negativo con ese destino. Por Markov en la estimación anterior, al menos la mitad de esos puentes tiene Σ exp(−Sᵢ)≤2C₀. Tras los h impares la imagen firmada del candidato es −1+(Q_*+1)(3/2)ʰ. Durante el puente su aditivo dividido por la ganancia es Σ 1/(3 exp Sᵢ), sobre los prefijos que preceden a un impar. Crece con cada impar y queda ≤2C₀/3. El modelo firmado sigue siendo negativo y las mitades finales conservan el signo. Las tres vecinas llevan valores positivos en toda la continuación. La altura física relativa al inicio supera uno hasta las mitades finales, cuando ocurre exactamente el descenso prescrito.

Bajo el sesgo a, los h y e bits fijados cuestan un factor separado de cero para k fijo. El puente restante ocupa al menos c(l+1)^(−3/2). Para la cota superior, toda palabra de primer descenso necesita n impares, pues la última mitad cambia de signo la ganancia respecto de uno. En sus primeros l−1 pasos el paseo desde ln g permanece no negativo y termina en una altura de [0,ln2]. Se aplica la cota superior de puente; incluir la última mitad sólo da un factor fijo. En ambos sentidos, al volver a la ley justa el cociente de probabilidades de cada palabra de ese peso es

    2^(−l) a^(−n)(1−a)^(n−l) ≍ₖ ρˡ,

pues n−al=Oₖ(1). El acoplamiento de los futuros bits con la ley justa se usa en densidad natural para cada l fijado. El paso posterior n→∞ da la estimación anunciada. Los relojes ilimitados de los tres visitantes se eliminan en cada fecha fija por el lema anterior.

[Núcleo algebraico en Lean](VicunasCuartoProtegido.lean) · [Cotejo de los sectores, de los signos y del reloj final](cotejar_cuarto_protegido.py) · [Evidencia](evidencia_cuarto_protegido.txt).
