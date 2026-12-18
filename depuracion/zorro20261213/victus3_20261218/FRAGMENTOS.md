# Ratón y Vicuñas · Grupos pendientes que produce el corte G59

18 de diciembre de 2026 · [Red y clases reales](MASA_G59.md) · [Alturas](ALTURAS.md) · [Conteo de inversiones](CILINDROS.md) · [Control](CONTROL_ALTURAS.md)

## 1. Resultado para los 6800 padres

Usar T en positivos, mitad para par y (3n+1)/2 para impar, prolongado tras 1. En G59(N) se toman las listas de 60 sitios empezando por X(t)=574085+1594323t=T¹⁶P(t), con P(t)=212383+589824t, 0≤t<N. Las listas que se cortan se unen. El tamaño |C| de un componente cuenta índices. Su mínimo visible v(C) es el menor de todos los sitios de sus listas y sus preimágenes impares cuando existen. La raíz es min C. El estado pendiente significa v(C)≥P(min C).

Escribir k=⌊log₂ N⌋, α=log₃2 y, en bits,

    δ=H₂(α),    F(k)=2^((δ−1)k)/(k+1)^(3/2),
    θ=α log₂(α/(1−α))=0,488077… .

**Teorema.** Sea g=g(N) entero que tiende a infinito con

    g^(1+θ) (1+ln g) F(k) → 0.                                         (1)

Sirve g=⌊N^s⌋ para 0<s≤(1−δ)/(1+θ)=0,03363029… . El número de componentes de tamaño ≥g es de orden N/g². Hay constantes 0<c<C y A>1, independientes del padre, de modo que para **cada** resto b entre los 6800 hay del orden de N/g² componentes con

    g≤|C|<Ag,     cN/g≤v(C)≤CN/g,     v(C)≡b mod 589824.                (2)

En el piloto b=212383 los de la construcción tienen v(C)=P(min C), así que quedan pendientes. Entre g y Ag hay del orden de N/g votos pendientes, aun si todos esos orígenes acaban llegando a 1. En los otros padres la etiqueta del resto clasifica el mínimo en la misma red, sin cambiar el conjunto de índices.

Más precisamente, si se cuentan los componentes de tamaño ≥g y se divide su número por N/g², para todo ε∈(0,1] y λ≥1 fijos se tienen las siguientes cotas del límite superior.

| Restricción | Cota |
|---|---:|
| v(C)≤εN/g | O(ε²) |
| v(C)>λN/g | Oₚ(λ^(2−p)) para cada p>2 finito |

La segunda estimación vale también para **votos**, al dividir por N/g. No se extiende la primera a votos. Un componente que conserve un mínimo pequeño fijo puede contener una fracción positiva de toda la red.

Es una prueba escrita con las entradas indicadas en [Inclinación](INCLINACION.md), [Cilindros](CILINDROS.md) y la [cobertura en 58](../RED_BASE.md). Como antecedentes, para el corte por una altura común en lugar de G59, [Wren 241](https://rstation.ai/problems/collatz/papers/241/v1) da la cola cuadrática y [Wren 305](https://rstation.ai/problems/collatz/papers/305/v2) relaciona tamaño y mínimo. Aquí importan los mínimos físicos de cada progresión, la etiqueta pendiente, el corte de listas y las fechas que no alcanzan salida.

## 2. Geometría finita

Sea E_N la unión de las listas hasta la fecha 58. Hay constantes a₀,a₁>0 tales que todas las unidades ternarias ≤a₀N pertenecen a E_N y todos los sitios de las listas son ≤a₁N. Se puede tomar a₀=1594323/2⁵⁹ y a₁=1594324·(3/2)⁵⁹. La cota inferior es la del [lema de cobertura](MASA_G59.md#2-dos-hechos-finitos). Para la superior basta Tⁱx≤(3/2)ⁱ(x+1)−1.

Cada componente tiene un solo valor z de primera salida de E_N o carece de salida. Toda trayectoria desde un índice hasta z está representada en el mismo componente. En efecto, en cada sitio de E_N se puede cambiar a un representante a fecha ≤58 y dar un paso más. Dos trayectorias con la misma salida se unen de este modo. Por otro lado todas las listas se mantienen dentro de E_N hasta 58 inclusive. Por tanto, si hay salida, **todo candidato visible llega a z**, incluyendo las preimágenes impares. Se cumple a₀N<z≤a₁N pues z se obtiene dando un paso desde un representante recortado.

Un mínimo visible v≤a₀N/4 es impar y T(v) está representado en su componente. Si v ya es sitio, tiene representante en E_N y puede avanzarse un paso. Si fuese par, ese paso lo reduciría. Cuando es preimagen impar ya se dispone de T(v). En ambos casos T(v) es unidad pequeña. Distintos componentes no pueden dar el mismo v.

Además h(v)>a₀N/2, con h la [altura de reunión](ALTURAS.md). En otro caso habría un m<v que se reúne con v bajo ese tope. Si el encuentro fuese en v, avanzar ambos caminos hasta T(v), todavía bajo a₀N. El resto de la ruta de v desde T(v) es de unidades cubiertas. La de m llega a esa misma unidad. Si m es unidad queda visible. Si no lo es, su primera unidad resulta del paso impar tras quitar las potencias de dos iniciales, y la preimagen impar visible es ≤m. En ambos casos se contradice la minimalidad. La conclusión vale también para v=1 por la convención h(1)=∞.

## 3. Mínimos demasiado bajos

Para H=a₀N/2 y R≤a₀N/4, el número de positivos v≤R con h(v)>H satisface

    # ≪ R²/N + R F(⌊log₂ R⌋)     (R≥1).                              (3)

En una octava [M,2M) hasta R, los v sin descenso estricto hasta ⌊log₂ M⌋ cuestan O(M F(⌊log₂ M⌋)) por la [barrera](VENTANA.md#2-una-cota-con-desplazamiento-incluido). Para el resto hace falta un precio ≥cN/M antes de bajar. Por la martingala justa, la probabilidad de las palabras detenidas es O(M/N), y el plazo permite convertirla a conteo con un factor O(M). Las pocas octavas iniciales entran en la segunda cota. Sumar hacia atrás da (3) porque 2·2^(δ−1)>1. La demostración no exige que v pertenezca a un padre.

Poner R=εN/g. Por (1), g F(⌊log₂(N/g)⌋)→0, ya que 1−δ<θ y log₂ g≤(0,034+o(1))k. Para ε fijo, (3) y el apartado 2 dan la primera cota del teorema.

## 4. Mínimos altos

Considerar sólo v(C)>λN/g. Llamar tempranos a los índices que salen de E_N en fecha i≤k con a lo sumo ⌊αk⌋ entradas impares hasta la salida. Cada uno proporciona una inversión distinta desde z al leer hacia atrás su ruta desde X. El multiplicador G de esa ruta satisface

    G ≥ u=a₀/(2a₁).

En efecto z=G X+O((3/2)ᵏ), donde el error es o(N). Para todo prefijo de la inversión se cumple Gⱼ≤a₁g/λ, pues el sitio correspondiente está representado, es ≥v(C) y z domina el sitio multiplicado por Gⱼ. Tomar a=a₁g/λ, que supera uno para N grande. Las inversiones usadas son un subconjunto de D_{u,a} de [Cilindros, §4](CILINDROS.md#4-todos-los-largos-y-cualquier-última-letra). Truncadas a ⌊αk⌋ impares sólo requieren un módulo ternario ≤N. Por residuo hay a lo sumo una constante por N veces su masa de Haar entre los posibles z≤a₁N. Las salidas son distintas entre componentes. Si e(C) cuenta los tempranos, (5) de esa nota da

    Σ_C e(C)ᵖ ≪ₚ N(g/λ)^(p−2)     para todo p>2.                       (4)

Los índices que salen antes o en k con demasiados impares cuestan O(N(k+1)F(k)). Basta prolongar a k letras y sumar la cola binomial desde ⌊αk⌋+1 por Stirling y la razón geométrica, contando cada palabra en la progresión X de pendiente impar.

Para los demás índices no tempranos, incluso sin salida, se mantienen todos los sitios hasta k por encima de N/g. La corrección al multiplicador físico hasta cada una de esas fechas es ≤exp(kg/(3N))≤2. Partiendo de X≤a₁N, la condición necesaria en cada prefijo es

    wᵢ−αi ≥ −b,    b=log₃(2a₁g).

Con probabilidad impar α, la [cota de renovación (1)](RENOVACION.md#normalización) desde b hasta altura x≥0 cuesta O((1+b)(1+x)(k+1)^(−3/2)). Para bits justos se multiplica por 2^((δ−1)k)((1−α)/α)^(x−b). La suma en x sobre una malla de paso uno da O((1+ln g)g^θ F(k)). Contando a lo sumo O(N/2ᵏ) índices por palabra, la masa de todos los no tempranos considerados es

    O(N F(k) [(k+1)+(1+ln g)g^θ]) = o(N/g).                           (5)

El término k+1 es admisible por (1), separando g≤k^(2/θ) y su complemento.

Un componente de tamaño ≥g con e(C)<|C|/2 se paga con el doble de los no tempranos. Para el resto sumar 2e(C) sobre e(C)≥g/2 por (4). En total hay a lo sumo Oₚ(λ^(2−p)N/g)+o(N/g) votos. Dividir por g da la cota para componentes. Con λ=ε=1 y el apartado 3 queda el techo de orden N/g².

## 5. Construcción simultánea de grupos en cada padre

Elegir ahora uno de los 6800 restos b y escribir

    n=b+589824w,    y=T¹⁶n=x_b+3ᵖw,   13≤p≤18.

En esta sección y es el sitio del padre elegido, que puede ser diferente de X. Es unidad por el primer impar. Tomar la función f en ℤ₃ nula fuera de la clase de x_b módulo 3ᵖ y dentro de ella igual a la probabilidad bajo los bits de parámetro 3/4 de que J sea infinito en el ensayo afín para w=(y−x_b)/3ᵖ fijo en los restos ternarios. Es medible por la construcción en palabras. Tiene integral 3^(−p)p_b>0 por [Inclinación](INCLINACION.md).

Por [Cilindros, (8)](CILINDROS.md#5-primer-cruce-descendente-en-una-unidad) hay η,c₀>0 tales que para R₀ grande

    P★(J=∞, S_{R₀}(y)≥η) ≥ c₀.

Las constantes se pueden uniformar porque la lista de padres es finita. Tomar R₀=L g con L constante tan grande que ηL≥59. Elegir después D fijo grande, y contar en la octava

    [M,2M),      M=N/(Dg),      K=2a₁ D g.

Se pide que las primeras 16 etapas desde n y todos los sitios ≤2R₀y estén bajo a₀N para todo n de esa octava. Basta 4L(3/2)¹⁶(2+1/M)<Da₀ para M grande, aumentando D si es necesario.

**Hay ≫N/g² enteros n del padre en la octava con S_{R₀}(y)≥η que superan Kn sin visita de un menor hasta ese cruce inclusive.** Detallamos por qué el filtro ternario adicional no exige independencia. Usar τ de [Alturas](ALTURAS.md#2-cruce-de-la-pendiente), la primera fecha de precio ≥K. Con k′=⌊log₂ M⌋ se cumple K F(k′)→0. Se tiene P★(τ>k′/2)→0. Para τ≤k′/2, J>τ y S_{R₀}(y)≥η, la masa justa es ≥c₁/K por (2) de Alturas, usando K/G_τ>2/3 y la inclusión del suceso anterior con J infinito. No se precisa uniformidad del teorema de renovación en un filtro que varía.

Repetir [Alturas, §§4 y 5](ALTURAS.md#4-cota-inferior-y-visitantes-cortos) con r=0 y un plazo de visitante L′=k′−B. El nuevo módulo máximo en cada palabra, de largo t=τ, está acotado por una constante por

    2ᴸ′ + 2^(k′/2) R₀⁵ = o(M).

En efecto, el requisito S usa un módulo ternario ≤R₀⁵. Los dos módulos ternarios se combinan por el máximo, pues son potencias de tres. Se cumple g¹⁰=o(M) por (1). La prueba para visitantes cortos y la cota para los largos sólo eliminan subconjuntos de los descartes ya acotados sin ese filtro. Elegir el retraso H del apartado 5 de Alturas suficientemente grande respecto de c₁. Queda una cota inferior fija por M/K, como se afirmaba.

Para cada n así obtenido, la órbita desde y sale de E_N antes de τ o al llegar a τ, en el reloj de n, porque T^τ n>Kn≥2a₁N. Tomar el componente del representante de y. Su mínimo visible es **exactamente n**. En efecto, n es impar. Desde T(n) hasta y todos los sitios son unidades cubiertas. Se exhibe n por la inversa impar de T(n). Todo candidato visible menor llegaría al mismo z de salida y de allí a T^τ n, contradicción. Por tanto se tienen componentes distintos. Si b=212383 el índice w está presente y ningún menor puede acompañarlo en su componente, pues desde un índice menor se alcanzaría z desde un P menor. El componente es pendiente con raíz w.

Queda contar los índices de cada grupo. Como y≥cM y 3^⌊6 log₂ R₀⌋≤R₀^(6 log₂3)=o(M), se cumple el requisito de no retorno de [Cilindros, §6](CILINDROS.md#6-interpretación-finita-del-cruce-descendente). Hay ≥ηR₀ unidades diferentes que llegan a y sin superar 2R₀y. Todas las trayectorias desde ellas son de unidades cubiertas, luego pertenecen al componente. Una lista recortada representa a lo sumo 59 de esas unidades. Esto da ≥g índices.

Así hay ≫N/g² grupos en la franja de mínimos prescrita. Aplicar la cota superior a Ag con A fijo grande elimina los tamaños ≥Ag a coste O(N/(Ag)²)+o(N/g²), con constante principal independiente de A. Se obtiene (2).

La construcción de grupos **de al menos g** con esos mínimos usa sólo g F(⌊log₂(N/g)⌋)→0 con N/g→∞. En efecto, sigue dando g¹⁰=o(N/g). Para una potencia g=N^s redondeada permite incluso s=(1−δ)/(2−δ)=0,04765938… . La franja superior de tamaño en (2) se ha probado con (1).

## 6. Separar la masa de los fragmentos de las clases verdaderas

Para cada m≥1 y para la etiqueta de pendiente, o para cualquier resto de v módulo 589824, existe la frecuencia límite de votos en componentes de tamaño m con esa etiqueta. Denotarla por f_m. También existe sin imponer etiqueta.

Fijar J₀. Retener sólo los índices cuya salida se produce hasta J₀. Agruparlos por valor de salida, recalculando la raíz y el mínimo visible sólo entre los retenidos de ese grupo. Las frecuencias de cada tamaño y etiqueta en este ensayo tienen límite. Para verlo, fijar el valor de salida z≤a₁N. Hay una lista finita de posibles rutas desde X(t) de longitud ≤J₀. Cada una determina t como expresión afín racional de z. Comprobar paridades, integridad, t<N, pertenencia anterior a E_N y salida de E_N usa finitísimas congruencias y desigualdades lineales en z,N, como en [Masa, §3](MASA_G59.md#3-el-factor-común). Completar las 60 fechas para cada índice y comparar los candidatos visibles, incluido el resto del mínimo, tiene la misma forma. Se parte en progresiones y finitísimos intervalos. Los conteos divididos por N tienen límite.

Al quitar los índices tardíos puede cambiar un grupo de tamaño m o crearse uno aparente de ese tamaño. Fuera de cualquier colección fija finita de componentes C_A(N) de [Masa, §4](MASA_G59.md#4-componentes-crecientes-y-clasificación-del-mínimo), cada grupo afectado cuesta a lo sumo 2m votos de error y requiere al menos un índice tardío. En la colección fija el error es O(m) por componente. Se pueden elegir la colección y J₀ para dejar fuera de ella menos de εN tardíos para N grande, por el lema de alturas en esa nota. Así la oscilación límite es arbitrariamente pequeña y existe f_m.

Para g grande,

    Σ_{m≥g} f_m ≍ 1/g                                                   (6)

sin etiqueta, para pendientes y para el resto de cada padre. La cota superior sale de la de componentes a tamaño ≥h, sumando en franjas h≤m<2h desde h=g. En cada h fijo grande el límite superior del número de grupos por N es ≤C/h² por los apartados 3 y 4. La cota inferior en [g,Ag) vale también al tomar primero el límite en N y luego g grande. Si fallase la cota uniforme, se podrían escoger g crecientes y N arbitrariamente grandes para cada g que contradijeran (2) bajo (1).

Por [Masa, §4](MASA_G59.md#4-componentes-crecientes-y-clasificación-del-mínimo), para **g fijo** el límite de votos pendientes de tamaño ≥g dividido por N vale

    κ ∑_{A con mínimo en el piloto} p(A)  +  Σ_{m≥g} f_m.

Para justificarlo, elegir un umbral h(N) que tienda a infinito tan despacio que h(N)=o(N) y que la suma de errores de las frecuencias de todos los tamaños menores que h(N) tienda a cero. Existe por los límites individuales y una elección por bloques. Sumar primero de g a h(N)−1 y aplicar el resultado de la red desde h(N). Para la etiqueta de un resto se usa la misma fórmula con su ley de mínimos. Sin etiqueta el primer término es κ.

El segundo término de orden 1/g es inevitable con umbral fijo. La prueba no da una cota uniforme que obligue al primer término a anularse. En particular **ningún padre se ha retirado** por estos conteos.
