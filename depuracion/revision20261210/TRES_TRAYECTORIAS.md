# Cigarras. Tres trayectorias distintas son más raras que dos

Sea x uniforme en las clases binarias. Se parte de un número fijo y finito de sitios 3^aᵢx+dᵢ con pesos iniciales enteros aᵢ≥0 y aditivos enteros fijos dᵢ. Cada uno sigue el atajo T. Se identifican dos trayectorias cuando coinciden a la vez el sitio y el peso; desde entonces siguen juntas. Sea Πₕ la partición en clases de fusión a fecha h. Para h≥2 se cumple

    P(Πₕ tiene al menos tres clases) ≤ C [1+ln h]^(3/2)/h.

C depende de la familia inicial. Si al principio hay al menos dos estados diferentes, la probabilidad de seguir con más de una clase es de orden h^(−1/2). Por tanto, condicionando a que falte alguna fusión, **la probabilidad de que queden exactamente dos clases tiende a uno**. Esta conclusión usa las cotas locales para parejas y prescinde del equivalente exacto de Leen.

## El producto de los dos desfases

Basta estudiar tres caminos: si una familia finita tiene tres clases, algún trío las representa. En un tramo con pesos estrictamente ordenados A<B<C llamemos G=B−A y J=C−B. Cada incremento de peso es un bit con media condicional 1/2. Para cualquier triple de bits a,b,c se tiene

    (b−a)(c−b) ≤ 0.

Así, el producto GJ es una supermartingala no negativa hasta la siguiente igualdad de pesos, incluido el paso que llega a ella. Para pasar del orden estricto al invertido tiene que haber igualdad. Antes de esa parada, la probabilidad de alcanzar G,J≥m es por tanto ≤G_inicial J_inicial/m². Basta detener primero a plazo finito y usar la desigualdad máxima. El signo anterior se verifica término a término aun cuando los tres bits estén relacionados. En cada cilindro, las dos prolongaciones dan triples de bits complementarios por la pendiente impar de las tres coordenadas. El [teorema finito en Lean](CigarrasTresPesos.lean) certifica que, para todo árbol binario adaptativo de profundidad n, m² por el número de prolongaciones que alcanzan ambos umbrales antes del empate es a lo sumo 2ⁿGJ. Incluye los casos de umbral ya alcanzado, empate inicial y horizonte cero.

Llamemos entrada al paso que deja tres pesos distintos después de haber dos o más empatados. En esa entrada algún par acaba de salir de nivel cero con paridades distintas y lleva diferencia uno. La otra diferencia adyacente es ≤la separación total de los pesos. Sólo se consideran entradas anteriores a la primera fusión del trío. Su número es a lo sumo el total de las salidas M de las tres parejas. Desde una fecha q≥1, su número esperado es O(1/√q), por la [cota del sesgo R_q](CIGARRAS_ORDEN_DE_LA_COLA.md#cota-con-constantes-y-sesgo-del-recuento-de-salidas), aplicando la cota desde q−1 si la entrada es en q. Las tres parejas tienen estados iniciales fijos. La suma esperada de todas las entradas es finita.

Antes de la primera fusión, la probabilidad de alcanzar **en alguna fecha** tres pesos separados dos a dos por al menos m≥2 es

    ≤ C [1+ln m]^(3/2)/m².

Una separación sin empate anterior cuesta O(1/m²) por el producto inicial. Para las entradas hasta m² divida el tiempo en ventanas [q,2q) con q diádico. Hasta 2q, salvo probabilidad O(m^(−4)), la diferencia entre el mayor y el menor peso está acotada por L_q=C₀+C₁√(q ln(2+m)). Cada cuenta, menos su peso inicial y la mitad del tiempo, es una martingala de incrementos justos ±1/2; la cota maximal exponencial para sus dos signos se obtiene deteniendo la exponencial en el primer cruce. Se eligen C₀,C₁ comunes a las tres. En una entrada de la ventana que respete ese límite, el producto inicial es ≤L_q. Se condiciona a cada entrada y se suma su probabilidad de alcanzar la separación m antes de otro empate. La contribución de la ventana es ≤C m^(−4)+C L_q/(m²√q). Hay O(1+ln m) ventanas. Para las entradas posteriores a m² sólo hace falta que el par recién separado pase de uno a m antes de volver a cero. Esta probabilidad es 1/m en el paseo de cambios, y quedan O(1/m) entradas en esperanza. Esto demuestra la estimación incluida toda la cola de tiempos.

## De la separación de pesos a tres sitios distintos

Sea F(h) la probabilidad de que las tres clases sigan distintas. Mire el instante j=⌊h/2⌋. Los tres interceptos formales iniciados en los dᵢ tienen momentos de raíz uniformemente acotados en cada fecha. Salvo O(h^(−3)), sus módulos en j son ≤h⁶. Si las tres clases viven y sus pesos están separados por m=⌈ε√h⌉ o más, se aplica la cota del producto, que da O_ε((1+ln h)^(3/2)/h). En otro caso hay una pareja de nivel g≤ε√h+1. Su aditivo d en la forma orientada satisface |d|≤(1+3ᵍ)h⁶ en el suceso anterior. La [cota uniforme de la cola de una pareja](CIGARRAS_ORDEN_DE_LA_COLA.md), condicionada a los bits en j, acota su probabilidad de seguir distinta en h por

    C[1+g+√ln(2+|d|)]/√(h−j) ≤ 1/4

si se fija ε suficientemente pequeño y después h suficientemente grande. Se elige la pareja mediante el residuo de la clase en j, rompiendo empates por índice. La contribución de esta posibilidad es ≤F(j)/4. En conjunto F(h)≤F(⌊h/2⌋)/4+C(1+ln h)^(3/2)/h. Una inducción da la cota del enunciado porque h/⌊h/2⌋≤3 para h≥2. Para dos o más clases iniciales, las cotas de pareja y la unión finita dan el orden h^(−1/2) para la supervivencia de alguna diferencia.

## Qué bipartición queda y qué coeficiente tiene

Sea τ el primer instante con a lo sumo dos clases. Tiene cola O((1+ln h)^(3/2)/h), de modo que E√τ<∞. En τ, si hay dos clases, sean B_τ su partición y e el estado orientado de sus dos representantes. Para cada bipartición fija B de la familia, **si se admite el equivalente de Leen sólo para parejas con estado inicial fijo**, entonces

    lim √h P(Πₕ=B) = E[1_{B_τ=B} κ(e)],     κ(g,d)=2[g+E_(g,d)M]/√π.

Si se entra directamente con una sola clase se asigna coeficiente cero. En particular, la constante es positiva precisamente para una bipartición realizable por algún prefijo finito. Un prefijo así da una cota inferior de orden 1/√h incluso sin el equivalente externo.

Para justificar la integración en una parada no acotada, la cota de pareja proporciona el mayorante C[1+g_τ+√ln(2+|d_τ|)] para √h veces la cola posterior cuando τ≤h/2. Tiene esperanza finita. Los incrementos centrados de cada peso tienen módulo 1/2. Por la desigualdad de Burkholder–Davis–Gundy a tiempo τ truncado, el máximo absoluto esperado de cada cuenta centrada es ≤C E√τ, al tener variación cuadrática τ/4. Se pasa al límite y se deduce E[g_τ]<∞. Alternativamente, hasta el tiempo 2q ese máximo tiene cola gaussiana; en τ∈[q,2q) se puede truncar en C√(q ln(2q)) y sumar la cota de τ en q diádicos. Para los interceptos, cada operación afín multiplica el módulo a lo sumo por 3/2 y añade ≤1/2; el ajuste 3^g entre ellos da ln(2+|d_τ|)≤C(1+τ) de manera determinista. Se aplica convergencia dominada para τ≤h/2 y se elimina τ>h/2 con √h P(τ>h/2)→0. La ley futura en cada clase de parada es la de una pareja. La identificación del coeficiente utiliza el [antecedente de Leen](../revision20261209/COTAS_CAPACIDADES.md); el control del tiempo τ se obtuvo arriba.

## La contribución de un tramo de longitud dos

En los [pares consecutivos de exponentes](PAREJAS_DE_EXPONENTES.md), fije la valuación a, la fase de los pares y el signo D=±1. Tras a+3 pasos, tres pares sucesivos tienen la ley de x,9x+D,81x+10D, con niveles iniciales 0,2,4. El sitio medio pertenece al par cuya longitud de tramo se observa. Sea F_D(n) la probabilidad de que estos tres estados sean todavía distintos tras otros n pasos y p_(g,d) la supervivencia de una pareja. Para h=a+3+n,

    2 P(Sₕ=2 | a,fase,D) = 2p_(2,D)(n) − p_(4,10D)(n) + F_D(n).

Para un tramo formado por un solo par, sus dos vecinos deben estar separados del central. Si los tres estados son todos distintos, los tres indicadores de desigualdad valen uno; si quedan dos estados se comprueban las tres biparticiones. La identidad se obtiene sumando los indicadores de separación del central con sus vecinos, restando el de los dos extremos y añadiendo el del trío distinto. Ambas comparaciones de vecinos tienen la misma ley por traslación entre pares. Así el error al usar únicamente las dos supervivencias es O((1+ln n)^(3/2)/n). Bajo Leen, el límite del lado izquierdo dividido por dos y multiplicado por √n es

    [2f(2,D)−f(4,10D)]/√π,      f(g,d)=E_(g,d)M.

El mismo argumento de biparticiones permite ir más allá del tamaño dos. Para cada s fijo, en la partición estacionaria sin condicionar, el límite c_s=lim √h P(Sₕ=s) existe bajo Leen: para cada posición posible del centro, se observa sólo la familia fija de s+2 grupos, incluidos los dos vecinos exteriores. Las particiones con tres o más clases aportan o(1/√h). Las biparticiones en que los s interiores coinciden y los dos vecinos pertenecen a la otra clase tienen el límite demostrado arriba. Se suman las s posiciones mutuamente excluyentes. Por tanto, para todo r>1,

    lim √h E[Sₕ^(−r)] = Σ_{s≥1} c_s/sʳ ∈ (0,∞).

La cola desde s>K está acotada uniformemente por K^(1−r)√h E[1/Sₕ]=O(K^(1−r)). La [clase que atrapa dos grupos](HUECO_DE_DOS.md) garantiza c₂>0, y sólo pueden contribuir tamaños pares. El valor de esta serie y la ley de la anchura macroscópica siguen abiertos. El orden de los momentos, sin identificar coeficientes, ya se obtiene sin el equivalente de Leen.

[Cotejo de tres órbitas y de las cinco particiones posibles](cotejar_tres_trayectorias.py) · [Lemas algebraicos en Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_tres_trayectorias.txt). El paso a los tiempos no acotados y la integración del coeficiente tienen prueba escrita.
