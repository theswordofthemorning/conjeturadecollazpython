# Cigarras y Vicuñas · El reloj del socio en una primera reunión tardía

18 de diciembre de 2026 · [Definiciones de los dos ensayos](SEPARACION.md) · [Sesgo](SESGO.md) · [Fechas individuales](ATOMOS.md) · [Perfil](PERFIL.md)

## 1. Resultado en densidad

Usamos los positivos con el atajo T, mitad en pares y (3n+1)/2 en impares, incluso tras 1. En el padre a se toma la densidad natural de los parámetros v≥0 de n=a+589824v. Un visitante es un entero m con 0<m<n que alcanza el sitio estudiado. El reloj j del origen y el reloj d del visitante son independientes. El peso de cada uno es su número de entradas impares antes de llegar. Los relojes pueden empezar en cero.

* J₁ es la primera fecha j≥0 en que hay visitante al centro Tʲn.
* J₃ es la primera fecha j≥16 con visitante al centro o visitantes a ambos lados de la terna de [Tres sitios](../TRES_SITIOS.md). Los dos visitantes pueden ser distintos.
* Jₑ,ᴰ usa las mismas fechas que Jₑ y exige que **cada** visitante empleado tenga a lo sumo D impares. Se prueba en **cada fecha**, no sólo al final. Se incluye el visitante de cero pasos. Un ensayo sin éxito recibe ∞.
* En Jₑ=j finito, Rₑ es el menor presupuesto entero D que ya da éxito en j. Es decir, Jₑ,ᴰ=j si y sólo si D≥Rₑ. En los dos lados se toma el máximo de los presupuestos necesarios. Se admite escoger el centro si es mejor.

Como en [Perfil](PERFIL.md), α=log₃2, p=1−α, λ=1/α, β=p/α, ρ=2^(H₂(α)−1) y F(t)=ρᵗ(t+1)^(−3/2). H₂ es la entropía binaria en bits. **Existen c,C>0, comunes a todos los padres, tales que para e=1,3, j,t,D≥0 enteros**

    dens(Jₑ=j, Rₑ>D) ≤ C F(j) exp(−c D^(1/3)),                         (1)
    0 ≤ dens(Jₑ,ᴰ>t)−dens(Jₑ>t) ≤ C F(t) exp(−c D^(1/3)).               (2)

En particular al condicionar a una primera fecha j grande, el presupuesto del visitante tiene todos los momentos acotados **uniformemente en j y a**. Se usa la cota inferior de [Átomos](ATOMOS.md) para esta última deducción. Lo mismo vale para el menor máximo de relojes en pasos, porque d≤λr para una primera solución de un sitio de r impares que no sea vacía, en el cálculo de densidades. En especial, para cualquier pérdida relativa positiva un solo reloj finito de los visitantes basta en todas las primeras fechas suficientemente grandes. El reloj del origen sigue sin cota. Los números c,C de la prueba no se evalúan aquí.

Las afirmaciones toman la densidad a fecha fija. Rₑ es un coste mínimo del certificado. No es el reloj de llegada del **menor entero de toda la clase**. Los contajes finitos con D se hacen en clases de residuos con la comparación afín, que incluye los empates. La transferencia al reloj ilimitado a fecha fija está en [Separación, §1](SEPARACION.md#1-el-ensayo), mediante el lema de imagen pequeña. Esta parte del argumento tiene el mismo alcance que el paso a reloj libre de [Weaver 178, §2](https://rstation.ai/problems/collatz/papers/178/v1). A continuación controlamos el coste **en la escala F(j)** al variar también el reloj j. Es una demostración escrita.

## 2. Sincronización uniforme para una lista que puede crecer

Considerar los estados (g,d₀) de [Sesgo](SESGO.md), que comparan Y y 3ᵍY+d₀. En este apartado dᵢ designa el aditivo y H la duración. Los bits b de Y son independientes con probabilidad α de impar. Si dᵢ es par la otra entrada c coincide con b, y si es impar son opuestas. Se usa la paridad con denominador impar. La actualización es

    g′=g+c−b,    d′=(3ᶜd+c−3^g′ b)/2.

El estado (0,0) es absorbente. Existen ε,c₁,C₁>0 tales que, para H≥1, la probabilidad de que **alguno** de los estados iniciales

    |g|≤ε H^(1/3),   d₀=z/3ᵏ,   0≤k≤ε H^(1/3),   |z|≤exp(ε H^(1/3))

siga sin sincronizar antes de H y termine con g_H≥−1 es a lo sumo C₁ exp(−c₁ H^(1/3)). Aquí se permite la primera sincronización en H.

Para verlo, fijar primero un estado. Por revelación de los bits de desacuerdo en el momento de usarlos, los cambios de g en esos instantes son una marcha de saltos ±1 con media 1−2α<0. Los instantes se conocen antes de leer el bit correspondiente. Si hay al menos γ H^(1/3) desacuerdos, tomar ε≤γ(2α−1)/4 y sumar la cota exponencial de Hoeffding sobre la cantidad de desacuerdos, sin condicionar en su número final. El regreso a g_H≥−1 cuesta O(exp(−c₂γ H^(1/3))) a H grande.

Fuera de un suceso de probabilidad ≤2H exp(−2H^(1/3)), el peso de todo prefijo de los bits b se aparta de su media en ≤H^(2/3). Con menos de γ H^(1/3) desacuerdos y γ,ε≤1, los niveles son ≤2H^(1/3) en valor absoluto. En cualquier intervalo de l pasos la suma de los c difiere de αl en ≤2H^(2/3)+H^(1/3). Por la fórmula de actualización, cada producto de multiplicadores 3ᶜ/2 es ≤exp(O(H^(2/3))). Hay ≤H aditivos de módulo ≤exp(O(H^(1/3))) antes de esos multiplicadores. La potencia de tres del denominador se acota por el mayor exponente inicial o encontrado, porque las sumas conservan esa cota y el numerador antes de dividir por dos es par. En particular en dᵢ≠0 se tiene

    v₂(dᵢ) ≤ K H^(2/3)

para K absoluto independiente de γ,ε. Una racha de acuerdos a nivel cero antes de sincronizar no puede ser más larga, pues en cada paso la valoración baja en uno. Para g≠0, e=v₂(3ᵍ−1) es O(log(H+2)). Mientras 0<v₂(d)<e, la valoración baja en uno. Para v₂(d)≥e, incluido d=0, exactamente una de las dos actualizaciones deja la valoración en e−1 y ocurre con probabilidad ≥p. Así L acuerdos seguidos desde una posición dada a nivel no nulo cuestan ≤α^max(0,L−e), condicionalmente al pasado. Para esta última cota se usa sólo la cota del nivel **al inicio** de la racha, sin condicionar en las desviaciones futuras.

Escoger γ>0 tan pequeño que 1/(3γ)>K. Para H grande tiene que haber una racha de longitud ≥H^(2/3)/(3γ) si los desacuerdos no alcanzan el umbral. No cabe en el nivel cero. En los otros niveles basta sumar en las H posiciones. Las pérdidas para un estado están entonces acotadas por C exp(−c₃ H^(1/3)), con c₃ independiente de ε pequeño. Al reducir ε una vez más, la unión sobre los estados de la lista cuesta a lo sumo el mismo orden con constante exponencial menor. Aumentar el prefactor cubre los H pequeños.

## 3. Preparar el testigo

Se usa la ley P* de [Separación](SEPARACION.md#1-el-ensayo), con letras inclinadas de probabilidad impar α y parámetro ternario uniforme independiente. El prefijo Pₐ de 16 letras del padre se exige sin renormalizar. Al olvidar condiciones sobre letras en una cota superior se puede olvidar también Pₐ. Tanto las comparaciones como la integridad de toda reunión finita se realizan sobre enteros arbitrariamente grandes de sus progresiones.

Escribir U para la palabra del origen de longitud j y peso w, Sᵢ=Kᵢ−αi para sus alturas y x=Sⱼ. En una fecha de primera reunión que todavía no certifica el presupuesto D se tiene Sᵢ≥0 para 0≤i≤j. En efecto, toda caída estricta da el visitante vacío, y en los padres las fechas anteriores a 16 tampoco tienen caída. Si el centro tiene visita se puede escoger el centro. Si hacen falta los dos lados se escoge uno sin visita de presupuesto D. En cualquiera de los casos fijar **un sitio con visita pero sin solución de presupuesto D**. En ese sitio elegir un visitante de reloj mínimo d y palabra V hacia delante de peso r. Entonces r>D. Si alguno de los sitios no tiene visitante no se usa como sitio elegido.

Con z=Tʲn, el sitio elegido es 3^δz+η, donde (δ,η)=(0,0) o bien (−1,−c/3),(1,c) con c=z mod 3 en {1,2}. La altura del precio exigido es x+δ. Es ≥0 pues, en caso contrario, el propio sitio sería menor que n. La última letra al leer V hacia atrás ha de ser impar. De otro modo, quitar la primera división hacia delante da otro visitante menor de reloj más corto. Cada prefijo inverso propio tiene altura ≤x+δ por la misma minimalidad y el test de pendientes. Como el último incremento es p,

    x+δ ≤ x′=r−αd ≤ x+δ+p,     d=j+⌊λ(r−δ−w)⌋,     r≤d≤λr.             (3)

La fórmula del piso usa p<α. Incluye el caso de igualdad de pendientes. Si V actúa como 3^x′(m+q′), entonces 0≤q′≤r/3. En efecto, cada impar aporta la ganancia inversa anterior a ese impar dividida por tres veces la ganancia final. Todas las anteriores son ≤3^(x+δ).

Probaremos la siguiente cota sin el factor entrópico de la densidad. Para un r≥1 fijado, la masa P* de las primeras reuniones con un testigo escogido como se acaba de indicar de peso r está acotada por

    C (j+1)^(−3/2) exp(−c r^(1/3)).                                  (4)

Basta contar todos los posibles testigos. Si δ=0 y j>0 no se permite una sincronización anterior de ese testigo con el origen, por ser la primera fecha. Para J₃ en j=16 puede haber reunión previa. En ese único caso la prueba usa directamente el apartado 5 para r grande y una constante para los r restantes. En los lados, el estado final distinto de (0,0) ya impide toda sincronización anterior.

En los cálculos de congruencias usaremos dos hechos. Una inversión de peso r exige un solo resto en el sitio elegido módulo 3ʳ. Por tanto fija a lo sumo dos restos de z módulo 3^(r−δ), separando los dos valores de c. Y una palabra de largo y peso fijos queda determinada por su término entero e en (3ʷn+e)/2ʲ. Se explica en [Puentes, §1](PUENTES.md#1-palabras-y-objetivo).

## 4. La inversión cabe en los impares de la palabra

Poner l=r−δ. Consideremos 1≤l≤w. Basta tratar r grande ya que los valores acotados se tratan también con la cota de puente desde cero hasta x≤pr+1 en la palabra entera. Cortar U antes de sus últimos l impares. El primer tramo tiene longitud a y altura u=w−l−αa≥0. El segundo de longitud H=j−a tiene peso l. Con h=H−d se cumple

    u ≤ αh = u+x′−x−δ ≤ u+p.

En particular h≥0. Sea Y el sitio del corte, q el desplazamiento de entrada del segundo tramo. Como todas las alturas del origen están sobre cero, 0≤q≤l·3ᵘ/3. La igualdad de sitios da para el visitante m

    m = 2^(−h) Y + b,
    b = 2^(−h) q + 3^(−x′)η − q′,        |b| ≤ C(1+r).             (5)

Para las estimaciones fijar a,w. El primer tramo, con su barrera y su altura final u, pesa a lo sumo C(1+u)(a+1)^(−3/2) por [Renovación, (1)](RENOVACION.md#normalización). Acotamos la probabilidad del segundo, sin imponerle la condición del padre. Los cálculos se aplican a las letras independientes antes de cualquier condicionamiento final.

**Si u es grande**, dado V hay O((1+r)3ᵘ) opciones para el segundo tramo. En efecto su término entero está entre cero y 3ˡl·3ᵘ/3, y queda fijado módulo 3ˡ salvo las dos opciones descritas. Cada opción pesa respecto de V

    (α/p)^(l−r) p^(H−d) ≤ C p^(λu).

Sumar primero sobre todas las V de longitud d, que por (3) está fijada. Tienen masa inclinada total ≤1. Queda C(1+r)(2p)^(λu), pues 3=2^λ y 2p<1. La estimación vale para todo u.

**Si u es pequeño**, avanzar h pasos desde Y, de peso k≤h, hasta Y′. Se compara ahora Y′ con m durante d pasos. La pendiente inicial de m respecto de Y′ es 3^(−k). El aditivo b′ cumple 3ᵏb′ entero por integridad y |b′|≤C(1+r), por (5) y la misma cota para el desplazamiento del tramo de h pasos. El nivel final es −k+r−(l−k)=δ≥−1, y el aditivo final es η. Por el apartado 3 no se ha sincronizado antes. Si u≤ε′ r^(1/3) con ε′ suficientemente pequeño, h≤λ(u+p) y d≥r permiten aplicar el apartado 2 a las d letras restantes. Para r grande los estados iniciales posibles caben en su lista, pues log(3ᵏ|b′|+1)≤h log 3+O(log(r+1)). Los h bits ya leídos pueden ser cualesquiera. Se obtiene C exp(−c r^(1/3)).

Combinando ambas cotas, con constantes positivas que se pueden disminuir, la masa del segundo tramo es

    ≤ C(1+r) exp(−c r^(1/3)−c′u).

Se usa u>ε′r^(1/3) para reservar parte del exponente en la primera cota y u≤ε′r^(1/3) en la segunda. Para sumar los cortes, observar que j=a+H≤a+λ(r+u+p). Por tanto

    (a+1)^(−3/2) ≤ C(1+r+u)^(3/2) (j+1)^(−3/2).

A w fijo las alturas u están separadas por α. Hay O(1+r) pesos w porque 0≤x≤pr+1. Tras sumar a,w, las potencias de r se absorben en la exponencial. Esto prueba (4) en el primer caso.

## 5. La inversión pide cifras ternarias adicionales

Supongamos v=r−δ−w>0. En este apartado v es el exceso de peso corregido. Ahora j≤λw≤λ(r+1) y h=d−j=⌊λv⌋≥0. Para una palabra V queda determinado z módulo 3^(w+v), con las dos opciones antes indicadas. Como el término e de U cumple 0≤e≤w3ʷ/3 por la barrera, hay O(1+w) posibilidades para U al reducir módulo 3ʷ. Para cada una, la probabilidad de legalidad en el parámetro ternario es ≤2·3^(2−v), pues en z el coeficiente de dicho parámetro es una unidad ternaria por 3^(w+2). La cota es válida también para j<16, con el prefijo impuesto.

La razón de los pesos de U y V en la ley inclinada es β^(v+δ) p^(−h). Como antes, a w fijo se suman todas las V de longitud d con coste total ≤1. El resultado para ese w es

    ≤ C(1+w) [β p^(−λ)/3]ᵛ = C(1+w) ρ^(λv).

La identidad se obtiene tomando logaritmos y usando λ=1/α. Se tiene ρ<1. Esto da (4) para v>ε′r^(1/3), ya que j=O(1+r) y hay O(1+r) pesos posibles.

Para v≤ε′r^(1/3), el encuentro obliga a

    m = 2ʰ 3^(−v) n + b,          |b|≤ C(1+r).

En efecto la pendiente es ≤1, el desplazamiento de entrada de U es ≤w/3 y se aplican las mismas cotas a η y q′ que en (5). Avanzar h pasos en m, con k impares. Se obtiene un estado inicial de nivel k−v con aditivo de denominador divisor de 3ᵛ y módulo a lo sumo C(1+r)(3/2)ʰ. El exponente del denominador se justifica porque ese aditivo es la diferencia de dos enteros tras multiplicar por 3ᵛ. Se comparan ahora j pasos, y j≥w=r−δ−v. De nuevo el nivel final es δ y no hubo sincronización antes. A ε′ pequeño y r grande aplica el apartado 2, incluso olvidando Pₐ y todas las restricciones ternarias. Como j es comparable a r, se obtiene (4) absorbiendo factores polinómicos. Se han cubierto todos los casos.

## 6. De la primera reunión al error para un horizonte arbitrario

Para j≥16, una condición sobre la palabra de j letras del padre y el parámetro ternario tiene en densidad el peso dado por la ley inclinada multiplicada por

    2¹⁶ ρʲ βˣ.

Toda pérdida de presupuesto exige x≥0, así que βˣ≤1. Sumar (4) en r>D da (1), reduciendo el exponente constante. Para j<16 se exige Pₐ completo y se usa la conversión a fecha 16, con factor acotado. Condicionar a Jₑ=j es legítimo para j grande por la cota inferior de Átomos.

Para (2), si la criba limitada llega viva a t y la verdadera tuvo éxito por primera vez en j≤t, hay un testigo perdido de peso r>D en j y se exige después la barrera cero hasta t. Dada la información hasta j y el parámetro ternario, la masa inclinada restante ponderada por β elevado a la altura final está acotada por

    C (1+x)(t−j+1)^(−3/2).

Esto resulta de (1) de Renovación sumando (1+y)βʸ sobre las alturas finales y≥0, separadas por uno. Para j<16 basta quitar en esta cota las condiciones de los bits que faltan del prefijo, usando la intersección de la primera reunión con la compatibilidad del trozo ya leído. El cálculo de (4) sólo necesita esos bits y el parámetro ternario. Al convertir a densidad a t≥16 se paga 2¹⁶ρᵗ. Usar 1+x≤2+pr y

    ∑_{j=0}^t (j+1)^(−3/2)(t−j+1)^(−3/2) ≤ C(t+1)^(−3/2),

por separación de las dos mitades. Se obtiene (2). Para t<16 se suma (1) con t acotado. La unión sobre r>D absorbe cualquier factor polinómico en una reducción de la constante exponencial.

## 7. Alcance

El ensayo puede sustituirse por reloj en pasos ≤K con el mismo tipo de cota, tomando D=⌊αK⌋. Se conservan los empates de precio y se usan los presupuestos en todas las fechas. El resultado justifica aproximar al mismo tiempo plazos arbitrariamente grandes y primeras fechas individuales por un problema de memoria finita en la parte ternaria. El peso binario acumulado sigue sin cota. En [Factores](FACTORES.md) se distingue esta aproximación de la versión que sólo mira ganancias estrictas desde 16. Ni una ni otra da un reloj fijo válido para todos los enteros.
