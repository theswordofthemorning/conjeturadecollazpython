# Cigarras. Supervivencia conjunta al descenso y al primer menor equilibrado

Se elige una palabra de paridad justa de h pasos del atajo T. Sea Eₕ el suceso en que todas las pendientes de los prefijos son ≥1 y hasta h no hay fusión con **ninguna** semilla menor a igual paso y peso. A plazo fijo la probabilidad es el número de clases binarias admisibles dividido por 2ʰ. Para cada representante positivo de una clase admisible, todos los valores hasta h son ≥la semilla y ningún entero positivo menor la alcanza de modo equilibrado en ese prefijo.

Ponga a=ln 2/ln 3 y B(p)=exp(−p ln p−(1−p)ln(1−p))/2. Entonces

    B(193/250) ≤ liminf P(Eₕ)^(1/h) ≤ limsup P(Eₕ)^(1/h) ≤ B(a).

Estas son las cotas de la derivación local por cambio de medida. La construcción inferior da conjuntos infinitos de palabras 2-ádicas que superan ambas cribas a todos los plazos. Esto produce muchas progresiones de enteros positivos para cada h. Una palabra infinita bajo la medida sesgada auxiliar no exhibe una órbita entera positiva divergente.

Si se permite un número K(h) de menores equilibrados que tienda a infinito, **por despacio que crezca**, la tasa de la supervivencia conjunta existe y es exactamente B(a). Vale también si K(h) limita el tamaño completo de la clase. Si se exige cero visitantes **mayores** equilibrados y ausencia de descenso la tasa también es B(a). Para la ley justa hay una comparación externa más fuerte. Weaver demuestra que la fracción que sobrevive hasta h a todos los menores, con cualquier reloj, tiene orden B(a)ʰ/(h+1)^(3/2). Es una cota inferior para Eₕ. Su cota de palabras sin descenso del §2 da el mismo orden por arriba. Así P(Eₕ) tiene ese orden, incluso para cero menores. La aportación del certificado local es la supervivencia a todos los plazos bajo una ley de paridades sesgada explícita. [Weaver, teorema 1 y §2](https://rstation.ai/problems/collatz/papers/178/v1). La [cola del primer menor sin imponer descenso](TASAS_DE_LAS_CLASES.md) satisface B(a)≤θ<0,977. La [fórmula de entropía](EXPONENTE_DEL_PRIMER_MENOR.md) determina θ=0,9762918832… .

## Cambiar la probabilidad de los bits

Tómense ahora bits independientes con probabilidad p de impar. Escriba Qⱼ=2ʲ/3^Sⱼ para la inversa de la pendiente, Bⱼ para el numerador aditivo y Uⱼ para la suma de Qᵢ sobre los pasos pares i<j. Un telescopado exacto da

    Bⱼ/3^Sⱼ = 1−Qⱼ+Uⱼ.

Cada impar aporta Qᵢ/3=Qᵢ−Qᵢ₊₁ al lado izquierdo, y cada par duplica Qᵢ. Si x+d se fusiona con x en j, ambas cuentas y por tanto ambos Qⱼ son iguales. Restar las dos identidades da d=Uⱼ(x)−Uⱼ(x+d). Permanece válido después de la fusión. Así todo vecino mayor que llegue alguna vez satisface d≤U∞(x).

Para p>a la ley fuerte da decaimiento exponencial de Qⱼ casi seguramente y U∞ finito. Por tanto hay sólo finitos vecinos mayores sincronizados en toda la vida. A plazo fijo la ley sesgada da el mismo peso a todas las palabras de una [clase completa](CLASE_COMPLETA_DE_FUSION.md), porque tienen el mismo Sₕ. Por simetría del rango, Nₕ⁻ tiene la misma ley que Nₕ⁺ y Pₚ(Nₕ⁻=0)=Eₚ[1/Nₕ]. Al crecer h los recuentos son crecientes. En consecuencia N∞⁻ es finito casi seguramente y Pₚ(N∞⁻=0)=Eₚ[1/N∞]>0. Se obtiene aquí una ley auxiliar muy distinta de la que dan los bits justos.

Para un suceso con probabilidad positiva bajo p a todos los plazos, proveniente de un suceso infinito de probabilidad positiva, se puede restringir a |Sₕ/h−p|≤ε con pérdida o(1) bajo p. Cada palabra tiene allí cociente entre probabilidad justa y sesgada al menos exp(h[ln B(p)−ε|ln(p/(1−p))|]). Enviando ε a cero se obtiene B(p) como cota inferior de la raíz h-ésima justa. Aplicado a N∞⁻=0 y dejando p↓a, mejora θ a θ≥B(a). Para la superior optimice min(3ˢ,binom(h,s)) en la nota de las tasas. Separando en s≤609h/1000 y el resto, por Chernoff la base es a lo sumo max(3^(609/1000)/2,B(609/1000))<0,977. Las comparaciones se certifican por potencias enteras.

## Imponer el descenso con presupuesto variable

Bajo p>a, una sucesión que comienza por L impares alcanza Q_L=(2/3)ᴸ. El supremo de los Q de la cola fresca y su U∞ son finitos casi seguramente. Por tanto para L fijo suficientemente grande hay probabilidad positiva de que a la vez Qⱼ≤1 para siempre y U∞<1, exigiendo esos L impares. En efecto en la cola se multiplican tanto Q como la nueva suma U por (2/3)ᴸ, y antes no se cobra ningún par. En este suceso no hay ningún vecino mayor equilibrado. Además N∞ es finito casi seguramente; una parte de probabilidad positiva tiene N∞≤Kₚ para algún entero fijo Kₚ. Para toda función K(h)→∞ conserva al menos esa parte para h grande.

La transferencia anterior y p↓a dan la base inferior B(a) tanto para cero mayores como para K(h) vecinos. En sentido inverso, que no descienda la pendiente hasta h exige Sₕ≥ah. La cola binomial justa da la base superior B(a). Los mismos dos extremos valen para la ausencia de descenso por sí sola. La demostración presupuestaria no fija Kₚ uniformemente al acercar p a a.

## Excluir también a todos los menores

Para una cota efectiva hace falta asegurar que los dos sucesos se superponen. Fijamos p=193/250=0,772 y un prefijo de l=16 bits. La media de U∞ en una cola fresca es

    mₚ = (1−p)/[1−2(1−p)−2p/3],

por no negatividad y la serie geométrica, ya que p>3/4. Además Qⱼ es supermartingala. Si ya hubo Qⱼ>1 en el prefijo, se carga uno a la probabilidad de descenso. En otro caso se carga a lo sumo min(1,Q_l) por la desigualdad máxima a tiempos finitos, y luego se quita el tope.

Para el riesgo de un vecino mayor, en el prefijo binario de x calcule

    A_x = min(13, min_{1≤d≤12} [d+U_l(x+d)]).

Todo vecino d>0 que llegue en cualquier fecha exige U∞(x)≥d+U_l(x+d): prolongue la fusión al menos hasta l y use la identidad de diferencias y la monotonía de las sumas. Para d≥13 se usa simplemente U∞(x)≥13. La suma futura de x es U_l(x)+Q_l U′ con U′ fresca. Si A_x>U_l(x), Markov da el coste min(1,Q_l mₚ/[A_x−U_l(x)]); en otro caso se carga uno. Cada coste se redondea hacia arriba en unidades de 2^(−20). Se promedian los dos riesgos **por separado** con pesos p^s(1−p)^(l−s). La probabilidad de algún vecino menor es igual a la de algún mayor por el rango en cada clase y el paso al límite. La unión con el descenso tiene coste inferior a uno.

El cotejo entero de los 65536 prefijos certifica que la probabilidad sesgada de sobrevivir para siempre a ambas cribas es al menos 135 por millón, y por tanto al menos 1/10000. No se afirma igualdad de los sucesos conjuntos al cambiar la dirección del vecino. Al transferir esta intersección se obtiene el primer extremo de la nota. Para cada h, el argumento equivale a contar progresiones completas módulo 2ʰ. El certificado de probabilidad positiva bajo p=193/250 se limita a visitas equilibradas. La convergencia universal sigue abierta.

Las identidades de los dos pasos y de la diferencia de sumas pares se verifican en [Lean](CigarrasClaseCompleta.lean).

[Censo exacto por trayectoria y por numerador afín](cotejar_descenso_menor.py) · [Evidencia](evidencia_descenso_menor.txt).
