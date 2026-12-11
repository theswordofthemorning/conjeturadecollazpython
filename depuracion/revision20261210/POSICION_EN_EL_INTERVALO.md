# Vicuñas. El exponente central ocupa una posición uniforme entre los extremos

Con m=8ᵇu−5, sea Vᵦ el conjunto de [exponentes cuyos grupos visitan antes del descenso](RADIO_DE_EXPONENTES.md), y sean Lᵦ,Uᵦ sus extremos. La densidad natural se toma en u a b fijo y después se deja crecer b. Ponga

    Wᵦ=(Uᵦ−Lᵦ)/√b,       Fᵦ=(b−Lᵦ)/(Uᵦ−Lᵦ).

Si el intervalo falta, es un punto o no contiene b, convengamos Fᵦ=0; para el conjunto vacío ponemos Wᵦ=0. Esas convenciones afectan a una fracción que tiende a cero. Entonces **Fᵦ converge en distribución a la uniforme en [0,1]**. Además se vuelve independiente de la anchura en el siguiente sentido: para toda función acotada Lipschitz f y toda función continua φ en [0,1],

    E[f(Wᵦ) φ(Fᵦ)] − E[f(Wᵦ)] ∫₀¹φ(x)dx → 0.

Por ejemplo, la probabilidad de que el extremo superior se aleje de b más del doble que el inferior tiende **a un tercio**. La probabilidad simétrica también tiende a un tercio. No se presupone que la anchura tenga ley límite única.

## Una partición estacionaria finita a cada plazo

Fije un número entero h≥1 de pasos tras la rampa. Escriba el exponente como e=b+j. Las posiciones después de la rampa tienen la forma 3^(2b−j)u−1 y sus pesos iniciales difieren en −j. Podemos extender los índices j a todos los enteros con una ley coherente. Para cualquier familia finita elija un índice superior J y use los sitios 3^(J−j)v−1 con v uniforme en los residuos binarios y pesos J−j. Cambiar J equivale a multiplicar el parámetro por una potencia impar de tres y añadir la misma constante a los pesos. La ley de igualdades de sitio y peso en h es la misma: en cada comparación con pesos iguales se cancela el término que contiene v. Esta construcción coincide con la ley original dentro del rango de exponentes físicos. En particular **trasladar todos los índices conserva la ley**.

Agrupe índices contiguos que tienen el mismo sitio y el mismo peso a fecha h. Cada tramo de esta partición de los enteros tiene longitud a lo sumo h+1: dos pesos que inicialmente distan más de h no pueden igualarse en el plazo. Sea Sₕ la longitud del tramo que contiene el índice cero y sea Aₕ el número de índices del tramo a su izquierda. Para 0≤a<s,

    P(Aₕ=a,Sₕ=s) = P(empieza un tramo de longitud s en el índice −a).

Por estacionariedad el miembro derecho es el mismo para cada a. Así, **condicionado a Sₕ=s, Aₕ es exactamente uniforme en 0,…,s−1**. Sumando sobre s se obtiene también

    E[1/Sₕ] = P(empieza un tramo en cero) = qₕ,

donde qₕ es la probabilidad de seguir sin fusión en h pasos para dos grupos contiguos. La [identidad de grupos](EXPONENTES_VISITANTES.md) y Cigarras dan qₕ=O(1/√h); el paseo desde nivel uno también da qₕ≥c/√h. En particular Sₕ tiende a infinito en probabilidad. El conteo de tramos es contiguo, incluso si dos tramos separados coinciden en sitio y peso.

## Transferencia de los tramos al primer descenso

Sea H=⌊b ln(9/8)/(ln 2−(ln 3)/2)⌋ y w=⌈b^(2/3)⌉. En cualquier franja fija |j|≤R√b, con probabilidad que tiende a uno los grupos visitantes son **exactamente** los grupos que en H están fusionados con el índice cero. Para justificar la igualdad simultánea, use la [prueba de llenado del intervalo](INTERVALO_DE_VISITANTES.md).

1. En una fecha h₀ que sea una fracción fija pequeña de b, el candidato y el grupo central se han fundido salvo O(1/√b), pues empezaron a distancia cuatro con el mismo peso. Los grupos de la franja forman un número acotado en esperanza de tramos en h₀.
2. Elegidos sus representantes en esa fecha, uniformemente en la selección la probabilidad de una primera fusión con el candidato en [H−3w,H+3w] y de tener interceptos controlados tiende a cero. El número de representantes se trunca primero en un M arbitrario y después se hace crecer M. La pérdida del control de los interceptos también tiene probabilidad que tiende a cero.
3. El descenso está entre t+H−w y t+H+w con probabilidad tendente a uno. Como las fusiones persisten, evaluar la visita antes de D o la igualdad en H da el mismo resultado para toda la franja en esas condiciones.

Sea [−A_H,S_H−1−A_H] el tramo de cero a fecha H. Sus dos extremos, trasladados de nuevo en b, distan respectivamente o(√b) en probabilidad de Lᵦ,Uᵦ. En efecto, con probabilidad tan próxima a uno como se desee, todos los visitantes quedan en un intervalo fijo |j|<R√b y se visita una franja interior |j|≤r√b con r>0. Por el [llenado](INTERVALO_DE_VISITANTES.md), salvo una capa de η√b en cada extremo todo índice entre Lᵦ y Uᵦ visita con probabilidad tendente a uno, para cualquier η>0. Tome η<r. En la franja ampliada a (R+1)√b la transferencia anterior es simultánea, por lo que el tramo central contiene todo el intervalo recortado y no puede rebasar los extremos verdaderos. Se deja tender η a cero y después la tolerancia de los radios.

En consecuencia Wᵦ−(S_H−1)/√b y (b−Lᵦ−A_H)/√b tienden a cero en probabilidad. Los anchos normalizados se mantienen separados de cero en probabilidad en el sentido de que lim_{r↓0} limsup_b P(Wᵦ<r)=0, por la inclusión interior. Por ello Fᵦ−A_H/(S_H−1) tiende a cero en probabilidad (se asigna cero si S_H=1). Condicionando a la longitud exacta, las medias de φ en esa última fracción son sumas equiespaciadas que convergen a la integral, porque S_H→∞ en probabilidad. En presencia de cualquier factor acotado que dependa de S_H vale el mismo argumento. Sustituir por Wᵦ en una función acotada Lipschitz prueba el enunciado. El ejemplo de lados en razón superior a dos corresponde a Fᵦ<1/3 y su frontera tiene probabilidad límite cero.

## Si se fijan bits de la semilla

La conclusión uniforme y la factorización con la anchura subsisten en cualquier progresión fija u≡a módulo 2ᵏ. Al desplazar los índices en d=ord_(2ᵏ)(3) se conserva el residuo de u. Así, condicionando además a la longitud s, las posiciones del centro tienen la misma masa en cada clase de posiciones módulo d. Condicionado también a esa clase, se obtiene una rejilla equiespaciada de paso d en 0,…,s−1. Como d es fijo y s tiende a infinito en probabilidad también bajo la condición inicial de masa positiva, las sumas sobre cada rejilla tienden a la misma integral. Los errores de transferencia al descenso de Vicuñas se mayoran por 2ᵏ veces los incondicionales. Esto cubre, por ejemplo, fijar la quinta salida después de las cuatro divisiones: sólo intervienen cinco bits y, al variar b, hay finitas clases posibles. Una congruencia adicional fija de módulo impar conserva las leyes binarias por el teorema chino y la reducción a plazos finitos.

Más generalmente, para todo observable acotado fijo de u medible en los enteros 2-ádicos, se puede multiplicar por ese observable el factor f(Wᵦ) en la identidad de esperanzas. Basta aproximarlo en media absoluta por funciones constantes sobre clases módulo 2ᵏ. La medida de Haar del parámetro u es la misma para todo b, así que el error de la aproximación es uniforme. Para observables meramente medibles esta última afirmación se formula sobre la ley de Haar; para las progresiones anteriores corresponde a las densidades naturales indicadas.

## Qué fija esta ley sobre la transición crítica

Para λ>0 fijo sea Pᵦ(±λ) la probabilidad de visita del grupo e=b±⌊λ√b⌋. En ambas direcciones,

    Pᵦ(±λ) − E[(1−λ/Wᵦ)₊] → 0,

donde se asigna cero al integrando para Wᵦ=0. Más generalmente, para x,y≥0 fijos la probabilidad de que ambos grupos b−⌊x√b⌋ y b+⌊y√b⌋ visiten difiere de E[(1−(x+y)/Wᵦ)₊] en una cantidad que tiende a cero. La misma expresión vale si se exige que **todos** los exponentes de ese intervalo visiten.

En efecto, restrínjase primero a r≤Wᵦ≤R, perdiendo una probabilidad arbitrariamente pequeña. En el tramo central de longitud s, la condición de cubrir ambos puntos permite exactamente max(0,s−⌊x√b⌋−⌊y√b⌋) valores de A_H. El cociente por s es la probabilidad condicionada a esa longitud. Los extremos reales pueden variar o(√b). Para cada extremo y cada punto fijo, la probabilidad de quedar a distancia ≤η√b del punto en el tramo central es ≤(2η√b+2)/s por la uniformidad discreta. Puede hacerse arbitrariamente pequeña. Fuera de esas capas coinciden la pertenencia al tramo central, la cobertura de ambos extremos y la visita simultánea de todo el intervalo correspondiente. El caso x=y=0 también sigue de la visita del centro. Se retiran r y R.

Así, cualquier ley límite subsecuencial de la anchura determina un perfil crítico común, simétrico y convexo en la distancia λ≥0. La fórmula reduce la determinación del perfil a la de **una sola longitud aleatoria**. La convergencia de esa longitud con b y su distribución concreta quedan abiertas.

[Cotejo exacto de la ley por traslación y del recíproco de la longitud](cotejar_posicion_intervalo.py) · [Evidencia](evidencia_posicion_intervalo.txt). La ley uniforme a plazo fijo se prueba por traslación. El paso a los grupos antes del descenso y las comparaciones de escala tienen prueba escrita.
