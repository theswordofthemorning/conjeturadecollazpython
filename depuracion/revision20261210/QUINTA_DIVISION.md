# Vicuñas. Siete vecinos en la primera visita de cualquier menor tras una rampa impar–impar–par

Sea b≥300, t=3b, m=8ᵇu−5>0 con u entero positivo y 9ᵇu≡5 módulo 32. Sea además 3|m. En esta progresión el atajo positivo T repite b veces impar–impar–par y luego toma cinco divisiones. **Entre el 71,9889 % y el 96,2963 % de los candidatos reciben su primera visita de cualquier menor exactamente en J=3b+5**, antes de descender. Un visitante es cualquier entero positivo a<m que pueda alcanzar un sitio de m, con reloj ilimitado. Los porcentajes son densidades naturales en la progresión especificada, a b fijo. El extremo superior de esta cota es 26/27. La [ley límite y su tasa de convergencia](LIMITE_QUINTA_DIVISION.md) estrechan este intervalo y cubren también los otros dos restos ternarios.

En cada candidato de la progresión, los siete vecinos a distancias **13, 14, 15, 30, 31, 33 y 35** llegan a Tᴶ(m) en exactamente J pasos y con el mismo número de salidas impares que m. Son todos los orígenes inferiores de igual reloj y peso que llegan a ese sitio. Ningún origen inferior de igual reloj y peso llega a los sitios anteriores. Esta parte vale ya para b≥30, incluso al quitar 3|m. En la fracción del primer párrafo pueden llegar otros menores con otro reloj en J. La altura en J da además D−J≥b log₂(9/8)−5, si D es el primer descenso, con D=∞ permitido.

## Las cinco divisiones y la lista exacta

La magnitud del modelo negativo sigue F(z)=z/2 si z es par y (3z−1)/2 si es impar. Sea z=d+5 para el visitante m−d. En t el candidato está en x=9ᵇu−5 con 2b impares. Si el visitante coincide en valor y peso después de k divisiones más, su palabra final W de k pasos tiene ℓ impares y aditivo B, con 2ᵏTᵏ(A)=3^ℓ A+B. Antes de W llevaba 2b−ℓ impares. Por el traslado binario, su entrada es 3^(2b−ℓ)u−Fᵗ(z). Cancelar la pendiente da

    v = Fᵗ(z) = (5+B)/3^ℓ.

Recíprocamente estas condiciones bastan. La entrada real satisface 3^ℓ A+B=9ᵇu−5≡0 módulo 2ᵏ. Cada palabra de k pasos tiene un único resto inicial módulo 2ᵏ. A k=4 los únicos pares (v,ℓ) son (5,0),(3,1),(2,1). A k=5 se añaden (7,1),(5,2),(3,3),(3,2),(2,3). Igualarse antes implica seguir igualado en k=4.

Si v es 5 o 7, compárese con el ciclo iniciado en v, que tras t pasos vuelve a v con 2b impares. En la primera entrada de z en el ciclo ya coincide la fase y su déficit de peso respecto a v ya es ℓ. Fuera del ciclo, cada salida impar aporta al producto 2ᵏFᵏ(z)/z un factor 3−1/x≥20/7. En el ciclo ese factor es ≤20/7. De ahí z≤v(20/7)^ℓ para un origen exterior. Los orígenes del propio ciclo se cotejan directamente. Para v=2 o 3 una trayectoria que llega allí no pasó por 1 ni por el ciclo de 5. Puede salir del 3 a lo sumo una vez. El único empeoramiento en el producto inferior anterior cuesta (20/7)/(8/3)=15/14. Así

    z ≤ v(15/14)(20/7)^ℓ (49/50)ᵇ,

pues 8/(20/7)²=49/50. Todas las posibilidades anteriores cumplen z≤75. En 90 pasos cada origen 6,…,75 está en 1, en el ciclo de 5 o en el ciclo de 17 de once pasos. El primero y el último evitan los cuatro objetivos. En el ciclo de 5 cada tres pasos se conserva la fase y se ganan dos impares. Basta por tanto el censo exacto en t=90 para todos los b≥30. Para k=4 no queda ningún origen menor. En k=5 dan los z=18,19,20,35,36,38,40. Al restar cinco salen las siete distancias anunciadas. La [unicidad en la rampa](RADIO_SUBLINEAL.md) da también el resultado hasta t independientemente. La menor pendiente en las cinco divisiones es (9/8)ᵇ/32>1 desde b=30, y a partir de J cada paso conserva al menos la mitad de la altura.

## Cómo excluir a cualquier menor hasta la cuarta división

Por propagación basta contar los visitantes de y=(9ᵇu−5)/16 en t+4. Su pendiente como función de m es P=(9/8)ᵇ/16. Se fija primero una cota finita al reloj del visitante. Para m grande una palabra con pendiente inferior a P falla. La igualdad de pendientes exigiría mismo reloj y peso y ya se excluyó. Si el reloj tiene menos de cuatro pasos tampoco alcanza P para b≥300. En otro caso se cortan sus últimos cuatro pasos W. Antes de W el blanco es

    X = 3^(2b−ℓ)u − v,     K = (9/8)ᵇ/3^ℓ,

y la ganancia hacia X debe superar K. Sólo hace falta v=5 con ℓ=0, o v=2,3 con ℓ=1. Un visitante con divisiones iniciales puede empezar en el primer impar y sigue siendo menor. Una palabra de puros pares no alcanza K. Los primeros q≤2b−ℓ tramos inversos que terminan en padres impares son legales también desde el modelo −v, pues X≡−v módulo 3^(2b−ℓ). En este modelo un origen −z tiene magnitud impar z>0. Para su camino de q impares y E pasos la ganancia es

    G = 3ᑫ/2ᴱ = (v/z) · ∏ [3h/(3h−1)],

donde h recorre las magnitudes de las salidas impares. La identidad procede de multiplicar los pasos de F.

**Blancos v=2,3.** Como antes, cada factor corrector es ≤21/20, salvo a lo sumo el correspondiente a h=3. Así G/K≤(45v/(14z))(49/50)ᵇ, menor que uno para b≥300. No llegan palabras con q≤2b−1. Fíjense ahora los primeros r=2b−1 tramos, de ganancia G. Tras invertirlos queda libre toda la cola ternaria excepto un dígito por 3|m. El [primer cruce cuadrático](../revision20261209/ANTEPASADOS_POR_FACTOR.md) acota la contribución por 3G²/K². Cada z puede aportar a lo sumo un camino a esa profundidad, porque ni 2 ni 3 son periódicos en F. Al sumar en z usando Σz⁻²≤2 y en ambos v queda, para estas dos palabras finales juntas, la cota

    Eᵦ = 6·13·(45/14)²·(49/50)^(2b).

**Blanco v=5.** Para cada q se compara con los q tramos del ciclo invertidos desde 5. Si q es par parten de z₀=5 y tienen ganancia H=(9/8)^(q/2). Si es impar parten de z₀=7 y tienen H=(3/4)(9/8)^((q−1)/2). Para un origen impar distinto del cíclico, los factores correctores después de su primera entrada en el ciclo son los del mismo sufijo cíclico. Antes de entrar proceden de impares ≥9 y no superan ninguno de los factores cíclicos. Por la identidad de producto, G/H≤z₀/z≤1. Aquí los impares inferiores a nueve fuera del ciclo terminan en 1. Por tanto para q≤2b ninguna ganancia supera K, y al igualarla el origen cíclico reproduce el candidato.

Para q=2b una preimagen no cíclica procede de un z impar que llega a 5 por primera vez tras Q impares pares en I pasos, con Q≤2b. El resto de su recorrido repite el ciclo. Póngase d=I−3Q/2. Entonces G/K=2^(−d)≤5/z<1, de donde d≥1. La preimagen física a este corte es 2ᵈ(m+5)−z. La cíclica es m. Como 3|m, sólo sus duplicaciones pueden llegar directamente a m, todas mayores.

El resto ternario del corte no cíclico es r=(5·2ᵈ−z) módulo 3. Para r=0 tampoco cabe más padre impar. Si r=1 o 2, se fija el exponente e del siguiente tramo inverso. Debe ser par o impar respectivamente. El sitio que queda tras ese tramo tiene todos sus dígitos ternarios libres, al recorrer m su progresión. Como 3/(2ᵉ2ᵈ)<1, la cota del primer cruce, sumada en e, da cᵣ4^(−d) con (c₀,c₁,c₂)=(0,3/5,12/5). Esta cota incluye el reloj sin tope. Para z>3001, G/K≤5/z limita el total a 60/3001. Para z≤3001, la suma exacta, incluyendo todos los Q pares aunque Q>2b, es 343239003/1342177280. La calcularon por separado el recorrido directo de cada z impar y el árbol inverso de primeras llegadas a 5. Los recorridos finitos requirieron a lo sumo 112 pasos y magnitud 413344.

La suma de esa fracción, 60/3001 y E₃₀₀ es menor que 280111/10⁶. Para cada b fijo se retira el límite al reloj mediante la [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md), en la progresión fija. Así se obtiene la cota inferior para la primera visita en J. La densidad existe por aproximación con palabras de reloj finito.

**Una fracción recibe visita antes.** Para m=81k+60 el origen a=64k+47<m llega en cinco pasos a 2m+1. A su vez, 2m+1=2^(3b+1)u−9 llega a x=9ᵇu−5 en 3b+1 pasos desde b≥2, como se ve trasladando el modelo que lleva 9 a 5 en siete pasos con cuatro impares y repitiendo el ciclo. Esta subprogresión ocupa 1/27 al condicionar a 3|m, independientemente de los bits fijados. Da el extremo superior.

El [cotejo](cotejar_quinta_division.py) verifica los sufijos, las reducciones finitas, las dos sumas y los recorridos físicos. [Lean](VicunasFases.lean) verifica la desigualdad de los modelos, las siete soluciones en la base, la altura y el visitante de 2m+1. La reducción de relojes ilimitados y la cota de densidad tienen prueba escrita. [Evidencia](evidencia_fases.txt).
