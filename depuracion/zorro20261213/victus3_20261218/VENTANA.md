# Ratón, Cigarras y Vicuñas · Del conteo por residuos a un intervalo de enteros

18 de diciembre de 2026 · [Plazos](PLAZO.md) · [Fechas individuales](ATOMOS.md) · [Control de la última salida](ULTIMA_SALIDA.md)

## 1. Resultado

El atajo T actúa en positivos por n/2 en los pares y (3n+1)/2 en los impares. Se continúa tras 1. En la fecha t del origen n un visitante de un sitio y es un m con 0<m<n y Tᵈm=y para alguna d≥0, sin imponer d=t. Usamos los ensayos centrales y de tres sitios de [Separación](SEPARACION.md#1-el-ensayo).

Tomar como población A todos los positivos para J₁ o uno de los 6800 padres para J₁ o J₃. Se cuenta J₁ desde 0 y J₃ desde 16. En el caso de los padres basta tomar t≥16. Denotar por M el módulo de A, respectivamente 1 o 589824. Sean

    N_A(X,t) = #{1≤n≤X : n∈A, Jₑ(n)>t},
    d_A(t)   = densidad relativa de Jₑ>t dentro de A,
    α=log₃2,   p=1−α,   ρ=2^(H₂(α)−1),   F(t)=ρᵗ/(t+1)^(3/2).

H₂ es la entropía binaria en bits. Se tiene 1/2<ρ<1. Para k=⌊log₂ X⌋ y t≤k poner B=k−t. **Uniformemente en esos enteros**,

    |N_A(X,t) − X d_A(t)/M| ≤ C X (B+1) F(k).                        (1)

C es absoluta para la lista fijada. En particular, dada la cota inferior de [Plazo](PLAZO.md), el error relativo es

    O((B+1)ρᴮ ((t+1)/(k+1))^(3/2)).

Tiende a cero cuando B→∞, sin imponer una velocidad mínima de crecimiento. También sirve para **la primera fecha exactamente t+1** tomando diferencias y usando [Átomos](ATOMOS.md) para la cota inferior. En el caso central global, [Weaver 178, v1, teorema 3](https://rstation.ai/problems/collatz/papers/178/v1) da una cota de error relativo con prefactor (k+1)⁴. Aquí la pérdida polinómica exterior al descenso exponencial sólo depende de la distancia B a la fecha binaria. La prueba de (1) es escrita y se da completa abajo. No requiere las cotas inferiores ni [Reloj del socio](RELOJ_SOCIO.md).

La idea clave es que **los orígenes sin visita corta se distinguen por su sitio en t**. Si llega un visitante muy tarde, se mira cuánto le queda en su excursión antes de caer bajo un piso fijo. El coste de una excursión que está por terminar depende de K−t y no del reloj total K del ensayo.

## 2. Una cota con desplazamiento incluido

Para una palabra U de i pasos y w entradas impares escribir

    S_i=w−αi,    Tⁱn=3^S_i (n+q_U),    q_U=(1/3)∑_{h<i, entrada h impar} 3^(−S_h).

Aquí y abajo la sumatoria empieza en la entrada cero. Bajo bits independientes **equitativos**, para cada C₀ fijo,

    E[(1+q_U) 1_{mín_{h≤i} S_h≥−C₀}] ≤ C₁ F(i).                       (2)

Usar la marcha inclinada con probabilidad impar α, multiplicando por ρⁱβ^S_i con β=p/α<1. Trasladar la barrera a cero. Por (1) de [Renovación](RENOVACION.md#normalización), para ir de C₀ a v≥0 sin salir en i pasos la masa está acotada por C(1+v)(i+1)^(−3/2). Sumar con β^(v−C₀) sobre la malla de paso uno. Para la contribución de q_U, partir en h y usar la misma cota en ambos trozos, con altura intermedia u≥0. Aparecen factores espaciales acotados en suma por

    C·3^(−u)(1+u)² βᵛ(1+v).

La suma temporal de (1+h)^(−3/2)(1+i−h)^(−3/2) es O((i+1)^(−3/2)). Esto prueba (2).

En lo que sigue se trabaja primero en una octava [N,2N) o en cualquier subintervalo suyo, N=2ᵏ. Si n está entre N/2 y 2N y las primeras i≤k etapas se mantienen ≥N/2, entonces S_h≥−C₀ para h≤i. En efecto,

    Tʰn ≤ 3^S_h n exp(2k/(3N)).

Se multiplica el error relativo de los pasos impares. En cada palabra hay a lo sumo O(N/2ⁱ) orígenes en ese intervalo por la biyección de paridades. El número de tales orígenes, y la suma de 1+q_U sobre ellos, son O(N F(i)). Se usará también la versión S_h≥−C₀ directamente. Se permite ampliar las constantes para las octavas pequeñas.

## 3. Cuánto cuesta no ver una visita larga

En el corte t se miran los sitios de índice δ,

    y=Tᵗn,    y₀=y,    y₋=(y−c)/3,    y₊=3y+c,     c=y mod 3.

El centro corresponde a δ=0 y los lados a −1,+1. En los padres el centro es unidad ternaria. El éxito de cualquiera de los dos ensayos en alguna fecha hasta t equivale a su éxito en t por [conservación](../TRES_SITIOS.md). Fijar **t≤K≤k**, L=K−t. Ensayar ahora sólo en t, admitiendo relojes de los visitantes d≤K, y exigir que no haya éxito. Llamar E_K a esa supervivencia física recortada. En E_K se cumplen dos propiedades.

1. Tⁱn≥n hasta t. Si no, el valor de la bajada es un menor que llega al centro en ≤t pasos.
2. El centro identifica al origen en E_K. De dos orígenes distintos con el mismo centro, el menor sería visitante del mayor en t pasos. Por tanto cada valor de un sitio fijado por δ identifica a lo sumo dos orígenes en E_K, pues hay a lo sumo dos centros de resto no nulo por cociente entero en la división por tres. El sitio derecho es inyectivo en el centro.

La diferencia entre E_K y la supervivencia real se cuenta eligiendo un sitio indispensable para el éxito en el cual hay visita pero ninguna de reloj ≤K. Basta sumar sobre las tres opciones, o sólo el centro. Elegir allí un visitante m de reloj mínimo d>K. Cada etapa desde 1 hasta d en su trayectoria es ≥n, pues una menor daría visita más rápida. En particular N/2≤m<2N a N grande y hay O(N F(K)) posibilidades para m por (2).

**Si el sitio y_δ permanece ≥N durante los L pasos siguientes**, concatenar las t letras de n con esas L letras de y_δ. Entre los n de una misma palabra inicial la pendiente de y_δ respecto del índice de paso 2ᵗ es 3^(w+δ), impar. Aquí w es el peso de las t letras y, para los lados, es ≥1, por lo que c ya está fijado y la potencia tiene exponente no negativo. Así las K letras juntas siguen identificando una clase módulo 2ᴷ. La altura de esta palabra concatenada se mantiene sobre una barrera constante. En efecto y_δ≤3y+2≤C N·3^S_t y el segundo trayecto permanece ≥N. El producto de sus multiplicadores de pendiente hasta cada paso es al menos N exp(−K/(3N))/y_δ. Por (2) se tienen a lo sumo O(N F(K)) orígenes.

**En otro caso** y_δ sale de [N,∞) dentro de L pasos. Para m, tomar la primera fecha ≥1 en que está bajo N. Esa fecha es posterior a d y está a distancia entre 1 y L de d. Por tanto, para el mismo m hay a lo sumo L fechas posibles de llegada a los sitios así elegidos. Por la propiedad 2 cada valor del sitio da a lo sumo dos n. Es irrelevante que el visitante se haya escogido entre varias posibilidades, o que haya retornos mucho después.

En total se pierde a lo sumo

    C (1+L) N F(K).                                                    (3)

La estimación no exige acotar la altura del encuentro ni el largo de las órbitas completas. La distinción entre L y K importa si t se acerca a k.

## 4. Ensayo por residuos y coste de una cifra

Escribir y_δ=3^δ y+η con η igual a 0,−c/3,c según el sitio. Para una inversión legal V de largo d y peso r, el entero inverso m satisface

    G (m+q_V) = n+q_U+η/3^(S_t+δ),       G=3^(r−w−δ)/2^(d−t).         (4)

A fecha y palabra fijas, admitir la visita en el ensayo afín si G>1 o, con G=1, si el aditivo da m<n. Esto equivale a admitirla para enteros suficientemente grandes de la progresión. La inversión de un positivo por pasos legales siempre es positiva. En los sitios laterales el posible caso y₋=0 es irrelevante en una clase fija para n grande y también en los conteos de supervivencia en octavas grandes, por la barrera del centro.

Para decidir con d≤K=t+L, si hay visita afín por un sitio se elige d mínimo en él. En d positivo el último paso al leer hacia atrás es impar, pues de ser par ya se tenía un visitante menor. Antes del último paso la ganancia no superaba la exigida. Así

    r−w−δ ≤ α(d−t)+p ≤ αL+p.

El caso de d=0 también cabe en la última cota porque w+δ≥0. La congruencia de legalidad de V pide r cifras ternarias del sitio y la palabra U ya da w+δ. El número de cifras ternarias que podrán hacer falta de n es a lo sumo Q_L=⌊αL+p⌋. En particular 3^Q_L≤3·2ᴸ. Los empates dependen sólo de las palabras y de c. El ensayo afín de supervivencia es por tanto una unión de clases módulo 2ᵗ3^Q_L, usando el mínimo común múltiplo con M si se prescribe el padre. Este módulo común es ≤C·2^(t+L).

Sea d_L la densidad **absoluta**, entre todos los enteros, de la supervivencia afín con la restricción de población A. La supervivencia exige S_i≥0 para i≤t, ya que un precio inferior al inicial en cualquier prefijo da el propio sitio de ese prefijo como visitante afín al centro de t. Por (2), d₀≤C F(t). Para t,K fijos, E_K coincide salvo un segmento finito con el ensayo afín. Al hacer crecer la octava en (3) se deduce

    0 ≤ d_L−d_A(t)/M ≤ C(1+L) F(t+L).                                  (5)

De hecho, esto demuestra la existencia de la densidad sin otro insumo. Los d_L decrecen. En toda subventana de la octava el conteo de E_K tiene error acotado a t,K fijos respecto de su densidad por periodicidad eventual. Por (3) el error dividido por N al sustituir el ensayo real cuesta a lo sumo el miembro derecho. Sumar en octavas y después tomar L→∞ da la densidad límite.

Para estimar el error al dejar crecer K con k, **no cobrar el módulo entero de la última criba**. Tomar primero las clases supervivientes de L=0 y luego restar por separado las clases que desaparecen en cada L=1,…,B. Una unión de clases de densidad d módulo m tiene a lo sumo md de error en cualquier intervalo de enteros, por redondeo de un conteo por clase. Cada diferencia usa el módulo mayor porque Q_L no disminuye. Por (5) la discrepancia del ensayo afín K=k es a lo sumo

    C 2ᵗ F(t) + C ∑_{L=1}^B 2^(t+L) (1+L) F(t+L)
        ≤ C′ 2ᵏ (1+B) F(k).                                            (6)

En la suma se puede sustituir F(t+L−1) por un múltiplo de F(t+L). La última desigualdad se sigue de 2ρ>1, absorbiendo el factor (1+B−L)^(3/2) en la cola geométrica.

## 5. Pasar del signo de la pendiente al signo físico con K=k

Aún hay que controlar que la parte inicial descartada para cada progresión no crezca demasiado. Usamos el siguiente hecho elemental. Para G de (4) y G≠1,

    |G−1| ≥ 2^(−1−|d−t|).

Si d≥t y r≥w+δ se resta con denominador 2^(d−t). Con r<w+δ en ese caso G≤1/3. Para d<t el único caso próximo a uno es una potencia de dos P=2^(t−d) dividida por una potencia de tres Q. Si Q≤2P se usa el denominador, y si Q>2P la distancia es mayor que 1/2. En particular para G>1 vale incluso |G−1|≥2^(−|d−t|).

En cualquiera de las dos discrepancias el centro de la ruta superviviente está alto hasta t. Para supervivencia física esto es la propiedad 1. Para supervivencia afín se tiene S_i≥0 hasta t, que también garantiza los valores físicos ≥n. En toda la octava grande, para k pasos o menos sobre el piso n, se tiene 3^S_i≥1/2 por el producto del apartado 2. En particular q_U≤2t/3 y |η/3^(S_t+δ)|≤4. Sólo se compara un sitio en el que los dos ensayos discrepan. El caso G=1 da el mismo resultado en ambos por (4).

**Supervivencia física y rechazo afín.** Hay una palabra admitida con G>1 cuyo m real es ≥n. Por (4),

    q_U+4 ≥ n(G−1) ≥ 2^(k−|d−t|).

Para d≥t el último término es ≥2ᵗ, imposible si t≥3. Para t<3 sólo se usa el centro, por lo que se puede quitar el 4 y vuelve a ser imposible. Para d<t se necesita q_U+4≥2ᴮ. La estimación ponderada (2) da a lo sumo C N F(t)2^(−B)≤C′ N F(k) casos.

**Supervivencia afín y rechazo físico.** Escoger el visitante físico más rápido en un sitio sin visita afín. Tiene d≤k y G<1. Por (4),

    q_V+4 ≥ n(1−G) ≥ 2^(k−1−|d−t|).

Para d>0 su origen m es ≥N/2 y cada sitio de 1 a d es ≥n por minimalidad. También 3^(r_i−αi)≥1/2 en el camino desde m a N grande, aplicando el producto relativo a una trayectoria no menor que m. Así q_V≤2d/3, cota válida asimismo en d=0. Si d<t y B≥5 se obtiene 2d/3+4≥2^(B+d−1), imposible. Para B<5 basta que el total de supervivientes esté acotado por C N F(t)≤C′ N F(k), por la barrera.

Si d≥t, hay que convertir un conteo de visitantes en uno de orígenes. En la misma octava, dos supervivientes **afines** con el mismo centro tienen el mismo peso w a N grande. En efecto los n+q_U se encuentran entre N y 2N+2k/3 y su razón no puede ser una potencia de tres distinta de 1. Si n es el mayor, la ruta del menor hasta ese centro constituye una visita de igual precio, con d=t y desempate favorable por ser menor. Contradicción. Por tanto también aquí hay a lo sumo dos orígenes por valor del sitio elegido. Para d=t=0 sólo se ensaya el centro y un menor a tiempo cero es imposible. Para los demás d≥t usamos (2) con los posibles m, pues q_V+4≥2^(k−d+t−1), y sumamos

    C N ∑_{d=t}^k F(d) 2^(−k+d−t) ≤ C′ N F(k).

La suma se controla por 2ρ>1. Hemos acotado las dos discrepancias sin una estimación diofántica de logaritmos.

## 6. Reunir las ventanas

En cualquier subintervalo de [2ᵏ,2ᵏ⁺¹) con k≥t, (3) a K=k compara supervivencia real y física recortada. El apartado 5 lleva al ensayo afín y (6) a su densidad. Finalmente (5) permite volver a la densidad real. El error absoluto conjunto es O(2ᵏ(1+B) F(k)).

Para [1,X], sumar hacia atrás por octavas. Los errores hasta llegar a la octava k′=t están dominados por el de la octava exterior, otra vez por 2ρ>1. En las octavas k′<t la supervivencia real exige al menos no bajar en los primeros k′ pasos, lo que da O(2^k′ F(k′)) por (2). Su suma y la masa prevista por la densidad son O(2ᵗ F(t)). Esto prueba (1). Las pocas octavas pequeñas no cambian la estimación.

## Consecuencia para la copa

Al aumentar el rango X se puede dejar que la diferencia entre la longitud binaria y el reloj t crezca tan lentamente como se quiera y seguir usando la densidad con error relativo tendente a cero. También se obtiene la comparación entre padres de [Perfil](PERFIL.md) en esta escala simultánea, para t y B tendiendo ambos a infinito. El rango **B acotado** no queda cubierto por la conclusión de error relativo pequeño. Para eliminar un parámetro individual todavía haría falta una regla que lo incluya.
