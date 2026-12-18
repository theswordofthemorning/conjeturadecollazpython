# Ratón y Leonas · Subir con tres impares de cada cuatro

18 de diciembre de 2026 · [Conversión a alturas de enteros](ALTURAS.md) · [Palabras afines](PUENTES.md) · [Niveles](../NIVELES_SIN_TOPE.md)

## 1. Dos leyes distintas

Se usa T en positivos, mitad en el par y (3x+1)/2 en el impar, con continuación tras 1. Fijar uno de los [6800 padres](../RAMA_IMPAR.md) y escribir

    n=a+589824v,   v≥0 entero,   X=T¹⁶n=x+3ᵖv=Λn+O(1),
    Λ=3^(p−2)/2¹⁶>1,   13≤p≤18.

Fijado el prefijo de 16 letras del padre, las letras desde X son independientes con probabilidad impar β. Se toma v con restos ternarios uniformes coherentes, independientes de las letras. Para β=1/2 se obtiene la ley por densidad natural en toda prueba con un número fijo de bits y cifras ternarias por el teorema chino del resto. Para **β=3/4** escribir P★. Esta segunda ley es auxiliar.

En el **ensayo afín** se exige que las divisibilidades de una inversión se cumplan en los restos elegidos y que la fuente resultante sea positiva y menor que n para los n suficientemente grandes de la progresión. Se comparan pendientes y después términos constantes, también en los empates. Se cuentan todas las palabras finitas, incluida la vacía. Decir que hay visita a Tʲn equivale a la existencia de una de esas inversiones. Cada visita se conserva al avanzar. Denotar por J la primera fecha j≥0 de visita, con J=∞ si no aparece. A cada fecha fija el ensayo se puede definir por unión creciente sobre el reloj del visitante. [Separación, §1](SEPARACION.md#1-el-ensayo) explica el paso al reloj libre en la ley de densidad. En la ley auxiliar bastan las operaciones con sucesos de palabras.

**Proposición.** Para cada padre se cumple

    pₐ = P★(J=∞) > 0.

También P★(J₃=∞)=pₐ para el [certificado de tres sitios](../TRES_SITIOS.md). En efecto, después de dos visitas laterales la terna se conserva y se llega a una visita central al cabo de un número finito de pasos salvo una cola íntegra de impares, de probabilidad nula bajo ambas leyes. Una visita central antes de 16 se conserva hasta 16.

La prueba es escrita con el [presupuesto numérico de niveles](../NIVELES_SIN_TOPE.md). No da probabilidad positiva de un contraejemplo entre los enteros. Con β=1/2 la probabilidad de J infinito es cero por el descenso de la pendiente.

## 2. Una selección uniforme en el largo k

Para una palabra W de largo k con r impares usar la notación de [Puentes, §1](PUENTES.md#1-palabras-y-objetivo).

    W(u)=R(u+q),    R=3ʳ/2ᵏ,    q=e/3ʳ≥0,    C=2ᵏW(−1)=e−3ʳ,    y*=C/2ᵏ.

Su probabilidad bajo P★ es 3ʳ/4ᵏ. Sea Rₘ el multiplicador de sus primeras m letras, con R₀=1. Una inversión V desde y* se considera legal si cumple los requisitos ternarios, sin exigir positividad formal. G(V) y q(V) son el multiplicador y el desplazamiento de la palabra **hacia delante** que deshace V. Si V tiene l impares y H pasos, pide un resto de y* módulo 3ˡ. A la inversa, dado ese resto, H y l, los q(V) posibles difieren por enteros no nulos. En efecto el numerador e(V) queda fijado módulo 3ˡ y determina la palabra para H,l fijos.

**Lema.** Hay D absoluto y una masa P★ acotada inferiormente por una constante positiva, a todo k suficientemente grande, de palabras W con r>0 que cumplen

1. q≤D y r es máximo entre las palabras de largo k con el mismo C.
2. Toda inversión legal con ≤r impares tiene G(V)≤DR.
3. Para las inversiones legales detenidas justo en el impar r, con k+j pasos,

       Σ 4^(−j) 2^(j/8) (1+q(V)^(1/4)) ≤ D.                          (1)

El parámetro D se fija antes de variar k. La altura R puede crecer.

### 2.1. Un conjunto de partida

Con b=(1+√3)/(2√2)<1 vale E★Rₘ^(−1/2)=bᵐ. Además q se escribe como la suma de 1/(3Rᵢ) sobre los índices i desde cero cuya letra siguiente es impar. Por subaditividad E★√q se acota uniformemente en k. Elegir ε>0 pequeño con 2^(ε/2)b<1, luego B≥1 grande. Por Markov se puede exigir a la vez

    q≤B,    Rₘ≥2^(εm)/B para todo m≤k

perdiendo menos de un cuarto de la masa. A k grande esto impone r>0.

### 2.2. Inversiones demasiado rápidas

Excluir las palabras que admitan desde y* alguna inversión con l≤r impares y G>2ᴬR. Basta tratar l≥1 para A grande, ya que R≥1/B. Cortar W justo antes de sus últimos l impares. Si el prefijo tiene m letras, escribir H=k−m y H+j para los largos del sufijo y de la inversión, respectivamente. La desigualdad obliga a

    j < −A−log₂ Rₘ.

Condicionado al prefijo, para j fijo cada inversión candidata de H+j pasos fija l y un resto de y* módulo 3ˡ. La palabra del sufijo lleva una entrada de denominador potencia de dos a y*, así que su e está fijado módulo 3ˡ. Su q es ≤BRₘ por composición. Hay a lo sumo 1+BRₘ opciones por inversión. Cada sufijo pesa 4ʲ veces la probabilidad inclinada de la inversión. Al sumar todas las inversiones de ese largo, **incluidos todos los l**, sus probabilidades suman a lo sumo uno.

La pérdida al sumar j para este prefijo está acotada por una constante por

    (1+BRₘ)4^(−A) Rₘ^(−2) ≪_B 4^(−A) 2^(−εm).

Para cada m se promedia en los prefijos admisibles sin renormalizar. Se suma en m y se fija A entero grande para perder menos de un cuarto.

### 2.3. Coste de los desvíos

Para las palabras conservadas j≥−A en (1). Acotamos la esperanza sin renormalizar de esa suma. A j≥0, para q(V)≤2ʲ la separación entera da a lo sumo 1+2ʲ posibilidades por W. Su contribución es O(2^(−5j/8)). Para q(V)>2ʲ se suma en orden inverso. A cada V de largo k+j le corresponden a lo sumo 1+B palabras W de largo k, pues el peso es el mismo y el resto de y* fija e(W) módulo 3ʳ. Se cumple

    P★(W) 4^(−j) = P★(V),
    1+q(V)^(1/4) ≤ 2·2^(−j/4)√q(V).

La esperanza uniforme de la raíz, aplicada a la palabra hacia delante, deja O_B(2^(−j/8)). Para los finitísimos j negativos, la primera identidad y la cota uniforme del momento también bastan, usando 1+q^(1/4)≤2+√q. Por Markov se puede imponer (1) con una constante fija conservando al menos un cuarto de la masa inicial.

### 2.4. Pasar a peso máximo

Reemplazar cada palabra retenida por la de peso máximo r+f en su C y largo. Tiene el mismo y*. Al invertir esa representación hasta el impar r se usan a lo sumo k−f pasos, así que 2ᶠR≤2ᴬR. En particular f≤A. El nuevo peso probabilístico es al menos el antiguo y la multiplicidad es ≤A+1, pues a peso fijo C determina la palabra. El nuevo q es 1+3^(−f)(q−1).

La cota de ganancia se conserva ampliando la constante en un factor (3/2)ᴬ, incluso si se añaden pares. Para (1) cortar en el impar r. Si desde allí se añaden h letras hay a lo sumo 2ʰ prolongaciones, cada una con desplazamiento a lo sumo 2ʰ(1+q(V)), por composición o por la suma de las potencias de dos. El factor adicional tras sumar es O(2ʰ4^(−h)2^(h/8)2^(h/4))=O(2^(−5h/8)). Se suma en h y queda probado el lema.

## 3. Proteger el comienzo

Imponer s impares desde X y a continuación una de las palabras seleccionadas, renombrada W de peso r. Escribir

    Y=(3/2)ˢ(X+1)−1,    Y(i)=3ⁱ(Y+1)−1,    y=W(Y)=R(Y+1)+y*.

Para dar visita a y una inversión necesita

    G ≥ Λ(3/2)ˢR.                                                       (2)

Con s grande D<(3/2)ˢ. Por la coincidencia de y e y* módulo 3ʳ y el lema, hace falta pasar el impar r. Cortar justo allí, con largo k+j, j≥−J₀ para J₀=⌈log₂ D⌉, aumentando D a 2 si hace falta. El sitio en el corte es

    2ʲ(Y+1)+z,    z=2ʲ(q(W)−1)−q(V).

Sean d y l los impares y pares añadidos hasta el final. La razón G/R es 2^(−j−l)(3/2)^d. Para d≤s, (2) obliga a j+l≤0 y d≥s−E para una constante E que sólo depende de J₀. Si d>s recortar en el impar añadido s. Quedan d′=min(d,s) impares añadidos y l′ pares hasta ese punto, usando la inversión completa cuando d≤s.

Fijar M>J₀+2. Para j≤M y l′≤M el término z es acotado en función de M,D por (1). Aplicamos el argumento de [Plazo, §3](PLAZO.md#3-los-tramos-cortos-de-la-inversión), detallando el punto donde importa el signo de j.

* Si j≥0, z es entero. En los siguientes d′ impares y l′ pares se pueden aplicar a z todas las mismas inversiones. El término 2ʲ(Y+1) lleva el factor 3ˢ antes de empezar y se pierde una cifra por impar. La integridad se comprueba en cualquier realización de las finitísimas letras y congruencias consideradas.
* Si j<0, continuar −j pasos para cumplir k, lo cual es posible para s grande. Sea f el número de impares en esos pasos. La nueva expresión es (Y+1)/3ᶠ+z′ con z′ entero acotado. Todavía se pueden retirar al menos s−E−J₀ impares y como máximo M pares en el término formal, por el mismo control de las cifras disponibles.

Desde un entero distinto de 0 y −1 ninguna inversión legal alcanza 0 o −1. Una letra par duplica el módulo y una impar lo contrae por un factor ≤3/4. Desde cero son imposibles los impares. Para s grande en función de M,D, el producto 2ᴹ(3/4)^(s−E−J₀) por la cota del término formal es <1. Por tanto ese término tiene que ser −1.

Cuando j≥0, avanzar j impares desde 2ʲ(Y+1)−1 da Y(j). Cuando j<0, deshacer los k pasos desde el valor formal −1 da una representación del mismo C con r+f impares, de modo que f=0 por maximalidad y se ha pasado por Y(0). En cualquiera de los casos la visita completa fuerza una visita a un Y(i) con 0≤i≤M.

El [presupuesto de niveles](../NIVELES_SIN_TOPE.md) descarta por esa causa una masa de restos ternarios de v a lo sumo **0,494787516527**, incluso dentro de los bits ya fijados. Para aplicar esa cota en el ensayo afín basta limitar todos los relojes a un entero arbitrario, realizar el test en progresiones y pasar a la unión creciente en el espacio de los restos. Aquí s,M,k y la palabra binaria están fijos. La inclinación de los bits no afecta a la distribución ternaria condicionada.

## 4. Proteger el final

Queda d>s y j>M o l′>M, entendiendo que d>s se impone en ambos casos. Escribir l=l′. Para cada V al impar r hay a lo sumo 2ˡ prolongaciones legales de s+l letras con s impares. El desplazamiento de cada una está en [0,2ˡ), pues se maximiza colocando todos los pares al principio de la palabra hacia delante. La legalidad fija el desplazamiento módulo uno.

Al retirar en total r+s impares el sitio pertenece a una clase fija módulo 3ᵖ y las siguientes cifras son uniformes. En efecto la pendiente en el parámetro libre de la clase binaria tiene exactamente p factores de tres. Para satisfacer (2) falta ganar al menos Λ2^(j+l)>1. En un punto uniforme en los restos ternarios la probabilidad de permitir ganancia ≥u>1 es ≤u⁻² por el [primer cruce](PLAZO.md#4-el-resto-de-las-inversiones-cuesta-poco). Cada palabra detenida, de peso b y largo h, pide masa 3^(−b) y al multiplicarla por el cuadrado de su ganancia da 3ᵇ/4ʰ. Esas palabras forman prefijos disjuntos. Restringir a la clase cuesta a lo sumo 3ᵖ.

El descarte es, por (1), a lo sumo

    3¹⁸ Σ_V 4^(−j) Σ_{l≥0, j>M o l>M} 2^(−l)
    ≤ 3¹⁸D (2·2^(−M/8) + 2^(J₀/8) 2^(−M)).

Fijar primero M para que esta cota sea <1/4. Elegir después s suficiente en el apartado anterior. Queda más de 1/4 de los restos en cada palabra seleccionada. La masa P★ de las s letras iniciales es (3/4)ˢ y el lema da una cota inferior fija para lo que viene a continuación. Resulta P★(J>16+s+k)≥c>0 uniformemente para todo k grande. Al decrecer los sucesos se obtiene la proposición. No se intercambió una unión de densidades de enteros con un límite en el largo de la palabra.

La selección se hace en el centro, sin imponer de antemano cuál de los dos lados deberá permanecer libre. La igualdad de las dos probabilidades de supervivencia infinita es la que permite usar el mismo factor en las [alturas](ALTURAS.md).
