# Ratón y Vicuñas · La constante de los grupos transitorios en cada padre

18 de diciembre de 2026 · [Orden y extremos](FRAGMENTOS.md) · [Entradas](ENTRADAS.md) · [Contraste con enteros](INTERVALO_GRUPOS.md)

## 1. Resultado

Se usa G59(N) de [Masa](MASA_G59.md) con T en positivos, mitad en el par y (3n+1)/2 en el impar, incluso tras 1. Las listas empiezan en X(i)=574085+1594323i=T¹⁶P(i) con P(i)=212383+589824i, 0≤i<N. Una contiene 60 sitios. Se unen las que se cortan. Se escribe |C| para el número de índices del componente y v(C) para su menor sitio o preimagen impar de sitio. La etiqueta de padre es el resto de v(C) módulo 589824. La etiqueta pendiente significa v(C)≥P(min C).

Tomar k=⌊log₂ N⌋, α=log₃2, δ=H₂(α) en bits, θ=α log₂(α/(1−α)), F(k)=2^((δ−1)k)/(k+1)^(3/2). Sea g entero que tiende a infinito con

    (1+ln g) g^(1+θ) F(k) → 0.                                        (1)

Por ejemplo g=⌊N^(1/30)⌋ sirve. Para una etiqueta E escribir N_g(E) para el número de componentes de tamaño al menos g con esa etiqueta.

**Teorema.** Para cada padre a de los 6800 se tiene

    g² N_g(a)/N → Cₐ = (d_E/2) (κ/ν₋)² E★[1_A 1_{Bₐ} W²] > 0.          (2)

El símbolo d_E se refiere siempre al recorte de la red E_N y es común a las etiquetas. Para los pendientes vale C₂₁₂₃₈₃. Para el conjunto de todos los componentes vale la suma de las 6800 constantes, también igual a

    d_E (κ/ν₋)² μ lim_{r→∞} r² π(ρ>r).

Para otro resto módulo 589824 el límite es cero. Se trata del **número de componentes**, no de la suma de sus tamaños.

En estas fórmulas ν₋=ln 2−(ln 3)/2 y μ=(3/4)ln 3−ln 2. La constante κ se define por las fracciones de índices que se mantienen bajo el [recorte a 58](MASA_G59.md#3-el-factor-común). π es la ley de Haar en ℤ₃ y ρ la densidad de Syracuse respecto de esa ley. En la [ley P★](FUENTE_GANADORA.md) se usan los trits de origen ξ uniformes e independientes de las letras, con probabilidad impar 3/4 desde el primer paso. A es el suceso J infinito del ensayo central afín de reunión con un menor, Bₐ la clase de origen del padre y W el [peso límite](PESO_FUENTE.md) en A. La constante d_E se define en el apartado 2. Todas las constantes de (2) tienen una expresión en leyes de palabras y restos sin conocer las clases verdaderas de Collatz.

Más precisamente, para 0<l<r fijos, restringiendo el conteo a

    l N/g ≤ v(C) < r N/g,

la expresión límite de (2) pasa a ser

    d_E ∫_l^r u P★(A, Bₐ, (κ/ν₋)W≥u) du.                              (3)

Esta prueba escrita usa los resultados de las notas enlazadas, incluida la entrada externa de [mezcla conjunta](TRITS_EXTRA.md) y la de [regularidad de restricciones reales](CILINDROS.md). Las constantes son de límite. No se ha dado una cota de error numérica a un corte experimental.

## 2. Factor de la salida

Para las alturas t=n/N considerar la función H de [Entradas, §1](ENTRADAS.md#1-el-corte-en-coordenadas-de-altura-y-restos) y sus cotas 0<c≤H≤C sobre las unidades. El modelo propaga el precio Gᵢ=3^wᵢ/2ⁱ y los trits ξᵢ de cada sitio. Desde un candidato impar de altura pequeña t, la primera salida en el modelo está en

    τ_t=min{i≥1 : tGᵢ>H(ξᵢ)}.

La primera letra I garantiza unidades desde la fecha uno. Bajo P★, en ese suceso, la deriva es positiva y τ_t es finita casi seguramente. Se tiene c<tG_τ≤3C/2 para t suficientemente pequeño. Existe un d_E con 2/(3C)≤d_E≤1/c tal que para toda función fija f acotada de las letras y los trits iniciales, nula fuera de la primera letra I,

    E★[f/(tG_τ)] → d_E E★ f     al bajar t a cero.                      (4)

Se integra sólo desde la primera I en el sentido de exigir la letra inicial, sin desplazar el origen de G. No se necesita que f sea observable al parar.

**Prueba.** Primero cruzar estrictamente c/t, con reloj σ. Sean x=ln(c/t) y Sᵢ=ln Gᵢ. Fijar m de modo que αm≥71. Al cruzar por primera vez se tiene S_σ>S_(σ−m) para t pequeño. Por tanto las m letras finales contienen al menos 71 impares. El término de entrada en los trits se ha multiplicado por una potencia de tres de exponente ≥71. Esas letras determinan ξ_σ módulo 3⁷¹ y, con los nuevos bits, todas las pruebas posteriores de H.

La pareja formada por S_σ−x y las m letras finales tiene una ley límite que no depende de un prefijo fijado antes. Para verlo, usar las palabras completas entre récords estrictos de S. Son independientes de la misma ley y los aumentos en logaritmo tienen la ley de Z del [apartado 2 de Alturas](ALTURAS.md#2-cruce-de-la-pendiente). En particular son positivos, acotados y no aritméticos. Una vez x>m ln(3/2) hay al menos m bloques. Fijar las m últimas palabras de récord y llamar z₁,…,z_m a sus aumentos. Sumar sobre la altura s del récord anterior a esos m bloques, incluida la altura cero. Se requiere

    x−Σ_{i≤m} zᵢ < s ≤ x−Σ_{i<m} zᵢ.

Por renovación de Blackwell la medida límite en ese intervalo es longitud dividida por E★Z. En el mismo cálculo el exceso u=s+Σ zᵢ−x se integra con du/E★Z en (0,z_m]. Los bloques anteriores a esos m se suman con la medida de renovación. El límite se multiplica por las probabilidades de las m palabras. Para sumarlas se puede pasar por una lista finita y después usar que la masa límite total es E★Z/E★Z=1. Queda una receta equivalente. Se toman m−1 bloques de récord ordinarios y un último bloque con ley ponderada por su altura z_m/E★Z. En él el exceso se toma uniforme en (0,z_m]. El reinicio tras un prefijo fijo traslada x una constante y no cambia el límite.

Desde ese cruce con posición c exp(u) continuar los bits inclinados frescos y las reglas de los trits hasta la primera posición que exceda su H, incluyendo el propio cruce. La esperanza del inverso de esa posición en la receta límite es **d_E**. Al limitar los bits adicionales a J, las discontinuidades para cada lista de palabras son sólo finitísimas alturas, de masa nula en el exceso. La cola de los pasos adicionales se hace uniformemente pequeña, pues basta superar C/c en la nueva trayectoria de precio y la deriva es positiva. Esto prueba (4) para un prefijo fijado y cualquier condición en los trits iniciales. Aproximar f en L¹ por esas funciones y usar la cota uniforme de la inversa de la posición.

## 3. Integración de los mínimos

El [paso a enteros](INTERVALO_GRUPOS.md) prueba la reducción siguiente para el rango l≤u<r, con u=ng/N. Poner t=u/g y τ=τ_t. Con H₀=⌈6 log₂ g⌉ y k como antes, sea B^reg la cuenta de [Entradas](ENTRADAS.md) limitada a caminos de largo ≤k y peso ≤⌊α(k−⌈log₂(k+1)⌉)⌋. En el destino se usa

    D(t)=B^reg_{tG_τ}(ξ_τ).

Para cada η∈(0,1) el conteo escalado de (3) queda entre las expresiones siguientes, con error tendente a cero. El signo + es la cota inferior, el signo − la superior.

    ∫_l^r u E★[1_A 1_{Bₐ} 1_{τ≤H₀} 1_{D(t)≥(1±η)g} / (t G_τ)] du.        (5)

Para contar todos se quita Bₐ y para pendientes se pide el padre piloto. Aunque A usa infinitas letras, el cambio de ley se hace antes con pruebas a fecha finita.

Para u fijo y t=u/g, sobre A se tiene P★(A,τ>H₀)→0, pues 6((3/4)log₂3−1)>1. Además,

    t D(t) → (κ/ν₋)W     en probabilidad sobre A con τ≤H₀.               (6)

En efecto, la cota superior sale de (3) de [Entradas](ENTRADAS.md#5-desde-un-sitio-bajo-hasta-la-primera-salida). Para la inferior fijar j≥1 y contar sólo las fuentes que pasan por ξⱼ y llegan a él en a lo sumo H₀ pasos. La prueba de (1) de Entradas sigue dando la misma convergencia local porque

    H₀ − ln(1/(t Gⱼ))/ν₋ ≫ log g

para j fijo. La parte omitida es o(1) en la masa ponderada por la estimación de la ventana de renovación, ya que 6(1−(log₂3)/2)>1. Al añadir el tramo hasta la salida esas palabras tienen a lo sumo 2H₀ letras y a lo sumo otros tantos impares. Por (1), log₂ g≤0,034k a k grande, de modo que caben en ambos límites de la cuenta regular. Dan la cota inferior con Wⱼ. Hacer j→∞ prueba (6).

Para casi todo u, pues las distribuciones tienen a lo sumo un número numerable de átomos, en (5) se puede sustituir la condición sobre D por (κ/ν₋)W≥(1±η)u, a coste o(1). El evento resultante está fijo y permite aplicar (4). El denominador está acotado inferiormente por c. Por convergencia dominada pasar al límite en u y después hacer η→0. Se obtiene (3).

## 4. De las franjas a toda la cola

Al enviar l a cero y r a infinito, las cotas de [Fragmentos, §§3 y 4](FRAGMENTOS.md) descartan los dos extremos para el **conteo de grupos**. Integrando u hasta (κ/ν₋)W se obtiene (2). El segundo momento de W sobre A es finito y W es positivo allí por [Peso de la fuente](PESO_FUENTE.md). La [masa positiva por padre](INCLINACION.md) y el reparto de A de [Fuente ganadora](FUENTE_GANADORA.md) dan exactamente los 6800 sumandos positivos. La identidad con la constante de la densidad ρ es (3) de Peso.

Para a fijo, sea f_m(a) la [fracción límite de votos de tamaño m](FRAGMENTOS.md#6-separar-la-masa-de-los-fragmentos-de-las-clases-verdaderas). En los pendientes se toma la etiqueta de pendiente en esa definición. Entonces

    Σ_{m≥g} f_m(a)/m ∼ Cₐ/g²,      Σ_{m≥g} f_m(a) ∼ 2 Cₐ/g.              (7)

En efecto a g fijo el límite de N_g(a)/N es la primera suma, pues todos los tamaños desde h cuestan a lo sumo 1/h en número relativo. Si su equivalente fallara, se elegirían g crecientes y para cada uno N tan grande que se cumpliera (1) en la sucesión y que el error respecto del límite fijo fuese o(1/g²), contradicción con (2). Para la segunda suma, llamar L_g a la primera y escribirla como g L_g + Σ_{j>g} L_j por sumación de colas.

## 5. Lo que queda sin decidir

Al tomar primero N→∞ con g fijo y luego estudiar g grande, la fracción de **votos** pendientes en grupos de tamaño al menos g tiene la expansión

    κ Σ_{A′ con mínimo en P} p(A′) + 2 C₂₁₂₃₈₃/g + o(1/g).

Aquí A′ es una clase verdadera de encuentro y p(A′) su densidad. Es la descomposición de [Fragmentos, §6](FRAGMENTOS.md#6-separar-la-masa-de-los-fragmentos-de-las-clases-verdaderas) con el equivalente de (7). Los dos límites en esta expansión están ordenados. No se ha probado ese error en votos si N y g crecen juntos.

La primera suma sigue siendo la incógnita que decide el piloto. Incluso si la suma fuese cero, se obtendría la contribución positiva de los grupos transitorios. Ni una frecuencia pequeña de grupos pendientes ni descontar su término principal en una red finita certifican el paso de 6800 a 6799.
