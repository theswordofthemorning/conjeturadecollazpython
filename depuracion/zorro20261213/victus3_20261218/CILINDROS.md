# Ratón y Vicuñas · Inversiones, cruces y conteos de fuentes

18 de diciembre de 2026 · [Compensación](../COMPENSA_TERNARIA.md) · [Aplicación en G59](FRAGMENTOS.md)

## 1. Qué se importa y qué hace falta

Desde y en ℤ₃ se eligen pasos inversos P, I, que llevan a 2y y (2y−1)/3. La I exige divisibilidad por tres. El mapa hacia delante es T, mitad en el par y (3x+1)/2 en el impar. Leer siempre las letras desde el destino. Para una palabra W de d letras con r impares, con rᵢ impares hasta la posición i empezando en 1, poner

    Gᵢ=3^rᵢ/2ⁱ,    G₀=1,    G=G_d,
    B=∑_{i con letra I} Gᵢ/3,    Q=B/G,    I_W={y : y≡B mod 3ʳ}.

El sitio inverso es (y−B)/G. La legalidad equivale a y∈I_W. A d,r fijos las Q de inversiones distintas desde el mismo y difieren en enteros no nulos por la [unicidad del numerador](PUENTES.md#1-palabras-y-objetivo). La medida π es Haar de masa uno en ℤ₃.

En una sucesión de bits justos las B tienden a Z en ℤ₃ y a R en los reales. Las distancias entre I sucesivas, contando la I de llegada y empezando en cero, son independientes con masa 2^(−h) para h≥1. Por eso es la ley de Syracuse en la convención de [Weaver 9 v2, teorema 16](https://rstation.ai/problems/collatz/papers/9/v2). Importamos de (B2) que la ley de Z restringida a R≤b tiene densidad de norma Lᵖ a lo sumo Cₚ(1+b)^(1−1/p) para cada p≥1 finito, con respecto a π. Es una entrada analítica externa.

Se conocen la [cola crítica de la densidad sin restricción](https://rstation.ai/problems/collatz/papers/146/v1) y los [momentos con multiplicador acotado](https://rstation.ai/problems/collatz/papers/305/v2), incluso con resultados más finos sobre la primera. Damos otra deducción de las cotas necesarias desde la entrada anterior para precisar el peso de **todas** las palabras en cada primer cruce. Para contar fuentes seguimos el argumento de cilindros de [Wren 241, §3](https://rstation.ai/problems/collatz/papers/241/v1), adaptado a recorridos sin barrera intermedia inferior en G. Para construir grupos usaremos un cruce descendente diferente, acoplado a la selección de los padres.

## 2. Multiplicidad del primer cruce ascendente

Sea L_A(y) el número de inversiones legales que cruzan G≥A por primera vez al terminar, con A≥1. Para A=1 tomar sólo la palabra vacía. Para todo p finito ≥1,

    ∫ L_Aᵖ dπ ≍ₚ A^(−2).                                               (1)

La ley de las palabras inclinadas con probabilidad impar 3/4 es P★(W)=3ʳ/4ᵈ. Se tiene π(I_W)=P★(W)/G². El cruce ocurre casi seguramente bajo P★ por la deriva positiva y A≤G<3A/2. Esto prueba (1) para p=1 y la parte inferior para los otros p.

Un hecho útil para cualquiera de las dos derivas no nulas es que el número de visitas de ln Gᵢ a un intervalo de longitud fija tiene momentos de todos los órdenes acotados uniformemente en la posición del intervalo. Desde la primera visita, la probabilidad de estar en el intervalo j pasos más tarde es O(exp(−cj)) por la desviación exponencial de una suma de pasos acotados de media no nula. Una unión sobre j≥h da cola exponencial para la duración desde la primera hasta la última visita. El argumento usa incrementos independientes después de la primera visita.

En el cruce bajo P★, Q tiene por tanto momentos uniformes de todos los órdenes. En efecto, antes del cruce, sumar Gᵢ/A en franjas de ancho uno por debajo de ln A cuesta a lo sumo la suma de sus ocupaciones con pesos exp(−j), j≥0. Se aplica Minkowski y el último paso añade 1/3 a Q. Para cualquier b≥1 y l grande se obtiene

    Σ_{W de cruce con Q>b} π(I_W) ≪ₗ A^(−2) b^(−l).                    (2)

Fijar una palabra W de cruce con r impares, largo d y ganancia G. Condicionar a y∈I_W. La esperanza del número de palabras W′ de cruce **con al menos r impares** y Q′≤b es O(b). Para verlo, cortar W′ en su impar r. El corte tiene d+j pasos, j≥0, pues un corte anterior tendría ganancia ≥2G, imposible antes del cruce o en él. Su B no supera el B de W′, que es ≤3Ab/2 por positividad. En ese largo, el resto de y módulo 3ʳ ya está dado y la separación de Q permite a lo sumo 1+(3b/2)2ʲ cortes.

Para cada corte compatible el nuevo sitio se distribuye según Haar al condicionar en I_W, pues se retiraron exactamente las r cifras dadas. Si j=0 el corte ya termina la palabra. Si j≥1 falta un primer cruce de A2ʲ/G>1, con esperanza a lo sumo (9/4)4^(−j) por el caso p=1. Sumar en j da lo afirmado.

Para un entero p≥2 contar p-tuplas de palabras, ordenadas por número creciente de impares con repeticiones permitidas. Los cilindros compatibles están anidados. Condicionar en todos los anteriores equivale a condicionar en el último de ellos. Si L es el conteo en una sola franja de Q con extremo superior b≥1, se sigue

    ∫ Lᵖ dπ ≤ p! (Cb)^(p−1) ∫ L dπ.

Aplicar (2) en (b/2,b] para b=2,4,8,…, y usar la primera esperanza en [0,1]. Sumar las normas Lᵖ por Minkowski, con l>p. Se obtiene (1). Para exponentes intermedios basta redondear hacia arriba, ya que L_A es entero. Las sumas positivas admiten truncación finita y paso al límite.

## 3. Densidades auxiliares

Sea H=sup Gᵢ para la sucesión justa, σ_a la densidad sin renormalizar de Z con H≤a y ρ la densidad completa. Con H≤2, R tiene todos los momentos bajo la ley restringida, por las ocupaciones del apartado anterior ahora con deriva negativa. Así σ₂ pertenece a todo Lᵖ finito. En efecto, sobre la franja b<R≤2b con H≤2 la norma L¹ es Oₗ(b^(−l)) para cada l y la L^(2p) crece a lo sumo como una potencia de b por la entrada del apartado 1. Interpolar por Hölder y sumar en b diádico, incluyendo R≤1 aparte.

La densidad correspondiente a A≤H<2A, A diádico ≥1, está dominada por

    ψ_A(y) = Σ_{W de cruce legal} G(W) σ₂((y−B(W))/G(W)).

En efecto, después del primer cruce la cola independiente debe tener máximo ≤2. El factor de densidad es **2^(−d)3ʳ=G**, ya que la imagen está en un cilindro de masa 3^(−r). Para p≥1,

    ∫ ψ_Aᵖ dπ ≪ₚ A^(p−2).                                                (3)

Para verlo, usar (Σ aᵢ)ᵖ≤L_A^(p−1) Σ aᵢᵖ y luego Cauchy en los pares (y,W) con y∈I_W. Tras sacar (3A/2)ᵖ, los dos factores al cuadrado son ∫L_A^(2p−1) y ∥σ₂∥_(2p)^(2p) ∫L_A, ambos Oₚ(A^(−2)). Otra vez la coordenada restante en cada cilindro es uniforme.

De (3) por Minkowski hasta A≤a, y sumando las masas L¹ por encima de a, se obtiene

    ∫ σ_aᵖ dπ ≪ₚ a^(p−2)    (p>2, a≥1),        π(ρ>t) ≪ t^(−2).          (4)

Para la segunda cota separar A≤t y A>t y usar Markov con p=3 y p=1, respectivamente. La primera usa que a lo sumo hay un último intervalo parcialmente incluido. Esto recupera las cotas de Weaver y Wren sin utilizar regularidad puntual en un entero especificado.

## 4. Todos los largos y cualquier última letra

Sea D_{u,a}(y) el número de inversiones legales con G≥u al terminar y Gᵢ≤a a lo largo de la palabra. Se admite la vacía y también terminar en P. Tomar u>0, a≥1, incluso a=∞. Entonces

    π(D_{u,∞}≥s) ≪ (us)^(−2),
    ∫ D_{u,a}ᵖ dπ ≪ₚ u^(−p) a^(p−2)    (p>2, a finito).                (5)

Primero, ∫D_{u,∞} dπ≤C/u. Ponderando cada palabra por su probabilidad justa, la integral es la esperanza de la suma de 1/G en las fechas con G≥u. Separar en franjas u2ʲ≤G<u2^(j+1), j≥0, y aplicar la ocupación uniforme.

Asignar a cada cilindro I la masa b(I) igual a la suma de uπ(I_W) sobre las palabras admitidas que lo definen. Para un cilindro J de profundidad r,

    Σ_{I⊆J} b(I) ≤ C ∫_J σ_{2a} dπ,                                    (6)

con σ_∞=ρ. Cortar cada palabra en su impar r, o en el origen para r=0. Para un prefijo W así, la masa de todas las prolongaciones posibles, contando la vacía, es a lo sumo

    uπ(I_W) ∫D_{u/G,∞} dπ ≤ C π(I_W) G = C 2^(−d).

Los prefijos son disjuntos como sucesos de bits y fijan Z∈J. Si el máximo del prefijo es ≤a, la probabilidad condicional de H≤2a es al menos 1/2. Basta que el máximo futuro relativo sea ≤2, por la desigualdad maximal para la martingala de precios con bits justos. Se obtiene (6), sin variar el prefijo conforme se lee su continuación.

Para f≥0 integrar uD_{u,a} contra f. Resulta la suma de b(I) por el promedio de f en I. A cada nivel de ese promedio usar los cilindros maximales disjuntos y (6), luego integrar los niveles. La cota es C∫ σ_{2a} Mf dπ, donde Mf es el supremo de los promedios en los cilindros que contienen al punto. Para p>2, Hölder y la desigualdad maximal en L^(p/(p−1)) dan la segunda de (5) por dualidad y (4). La desigualdad maximal se obtiene también integrando tπ(Mf>t)≤∫_{Mf>t} f y aplicando Hölder.

Para a=∞ tomar f indicador de E de medida h. A nivel t∈(0,1), los cilindros maximales cubren masa ≤min(1,h/t). Por (4) la integral de ρ en esa unión es O(√min(1,h/t)), por integración de su cola. Así u∫_E D_{u,∞} dπ≪√h. Tomar E={D_{u,∞}≥s} prueba la primera de (5).

## 5. Primer cruce descendente en una unidad

Sea R₀>1 real, y parar ahora los bits justos en el **primer** i con Gᵢ≤1/R₀. Retener sólo cruces de largo d≤⌊6 log₂ R₀⌋ con al menos una I. Poner

    S_{R₀}(y)= Σ_{W retenida, y∈I_W} G(W).

Para toda función medible acotada f en ℤ₃,

    ∫ f S_{R₀} dπ → ∫ f ρ dπ,    π(S_{R₀}>t) ≪ t^(−2).                  (7)

En efecto, S_{R₀}≤D_{1/(2R₀),∞}/R₀ por el último paso par. Esto da la cola y la integrabilidad uniforme. La masa de cada término es 2^(−d), y el cruce cumple el plazo con probabilidad que tiende a uno. La deriva hacia abajo en bits es 1−(log₂3)/2>1/6. Además el número de impares al cruzar tiende a infinito casi seguramente. En un cilindro fijo los prefijos de cruce con suficientes impares deciden la pertenencia de Z. Se obtiene (7) para uniones finitas de cilindros. Para funciones medibles acotadas aproximar en L¹ por funciones cilíndricas del mismo tope y truncar las densidades, con errores uniformes por las colas. No se afirma convergencia puntual.

**Positividad auxiliar.** La densidad ρ es positiva casi en todas las unidades. La ley de Z está soportada en las unidades por la primera I. Al condicionar el primer bit a P se pasa de Z independiente a Z/2, por lo que ρ(y)≥ρ(2y)/2 casi en todas partes. El conjunto {ρ=0} es así invariante salvo nulos por la multiplicación por dos, que conserva Haar. En las unidades esta transformación es ergódica. En efecto las potencias de dos recorren las unidades módulo 3ʲ en un ciclo, pues el orden inicial es 2 y v₃(4^(3ⁱ)−1)=i+1 por el binomio. Las medias condicionales de cualquier indicador invariante son iguales en todas las celdas de cada nivel de unidades. Al pasar al límite el indicador es constante. La integral de ρ es uno y se obtiene la afirmación.

En particular, si 0≤f≤1 tiene integral positiva en una clase de unidades y se anula fuera de ella, existen η,c>0 fijos tales que, para R₀ grande,

    ∫_{S_{R₀}≥η} f dπ ≥ c.                                            (8)

Se usa (7), se quita S<η y se trunca S a una altura grande fija. Esta conclusión permite imponer una condición de supervivencia hacia delante que **depende de los mismos restos ternarios** que la población de fuentes.

## 6. Interpretación finita del cruce descendente

Para cada cruce retenido en un entero y>0 hay un camino inverso de enteros positivos. Todas sus posiciones son ≤2R₀y, por la fórmula (y−Bᵢ)/Gᵢ. Antes de retirar la última I se está en una unidad z. Desde z se llega a y en a lo sumo ⌊6 log₂ R₀⌋ pasos. Si y no tiene retorno de largo positivo hasta ese plazo, **distintos cruces dan unidades z distintas**. Dos fechas desde el mismo z darían un retorno de y. A igual fecha, el tramo hasta y es único por determinismo y al invertir faltan exactamente una I y los pares necesarios para el primer cruce, cuyo número está fijado. Se ha excluido la palabra de puros pares.

Por ello en S_{R₀}(y)≥η hay al menos ηR₀ unidades distintas con ese camino a y. Basta y>3^⌊6 log₂ R₀⌋ para excluir los retornos. En efecto, una vuelta de largo h impone (2ʰ−3ʳ)y=e con entero positivo en el coeficiente y e≤3ʰ−2ʰ por la cota de todas las letras impares.

Las decisiones en (7) para S_{R₀} requieren a lo sumo ⌊5 log₃ R₀⌋ cifras ternarias, pues 3ʳ≤2ᵈ/R₀≤R₀⁵. Se trata de una prueba escrita. El [control finito](CONTROL_ALTURAS.md) distingue las comprobaciones de palabras de las entradas analíticas.
