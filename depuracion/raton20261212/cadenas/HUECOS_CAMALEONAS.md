# Camaleonas · El coste de los huecos según su posición

13-12-2026 · [Camaleonas](../CAMALEONAS.md) · [Ratón](../RATON.md) · [Primera cota por intervalos](INTERVALOS_CAMALEONAS.md)

## Dos resultados para las mezclas

Tomamos T(z)=z/2 en los pares y (3z+1)/2 en los impares, x entero positivo menor que 2^B y x_t=T^t x, también después de visitar 1. Leemos n+33 entradas. De las n ventanas de 34, llamamos incompatibles a las que no siguen a ninguna de las quince fases de los ciclos negativos de −1, −5 y −17. Se permite cambiar de fase y de fantasma entre ventanas.

Se eligen r intervalos de entradas [u,u+l) de longitudes enteras l≥0 que toquen todas las ventanas incompatibles. Pueden elegirse después de ver la palabra. U es su unión restringida a [0,n), de modo que los solapamientos sólo cuentan una vez. Sea

    α = log₂ 3,        β = α−1,        λ = 1/α = log₃ 2 = 0,63092975…
    W = Σ_{0≤t<n} 1/(B+33+t),          W(U) = Σ_{t∈U} 1/(B+33+t).

**Longitud ordinaria.** Para cada r fijo y cada η>0, si n/(B+1) es suficientemente grande en función de r,η, entonces

    |U| ≥ (λ−η)n.                                                (1)

Se eleva así el límite inferior anterior de 1/33 a log₃ 2. El porcentaje mide los sitios dentro de los intervalos. Un intervalo puede tocar muchas ventanas y contener sitios sin error.

**Peso según la posición.** Para cada M≥0 fijo y cada η>0, si r≤M W y W es suficientemente grande en función de M,η, entonces

    W(U) ≥ (λ−η) W.                                               (2)

Aquí r puede crecer como el logaritmo de la longitud relativa. Cada sitio al principio pesa más que uno al final. Por ejemplo, con B fijo, el prefijo hasta ⌊n^(2/3)⌋ contiene una fracción ordinaria tendente a cero y una fracción de peso tendente a 2/3. Este ejemplo sólo ilustra la diferencia entre medidas. No se afirma que ese prefijo toque las ventanas de una órbita.

Se emplea el [teorema 2.3 de Schlickewei en la exposición de Bilu](https://arxiv.org/pdf/0907.2098#page=4). La prueba de la estimación local se da por escrito. Lean verifica partes de esa prueba y las deducciones de (1) y (2), recibiendo la estimación como argumento. No se conocen aquí umbrales numéricos. No se requiere Rhin, abc, LBH ni una hipótesis sobre la distribución de las paridades.

## El enunciado local

Para cada t en [0,n) se asigna una etiqueta c(t) entre 0 y H, con H≥1. Si es cero se permite cualquier entrada y se llama hueco. Si c(t)=h>0 se requiere que x_t y x_{t+h} sean distintos y tengan la misma paridad. Es una comparación con la propia órbita desplazada. El valor c(n) sólo interviene al contar los cortes entre i e i+1 para 0≤i<n. Se puede igualar a la última etiqueta. Sean L el número de entradas con etiqueta positiva y p el de impares en los huecos.

**PrecioFijo.** Para cada entero R≥0 y cada ε>0 existe C entero, independiente de x,B,H,n, tal que con a lo sumo R cortes,

    L − β p ≤ B + ε n + C H.                                     (3)

El hecho crucial es que el coeficiente de B es uno para cualquier R y el cargo β sólo afecta a los impares de los huecos. Ni el ancho del hueco mayor ni el número de pares se multiplican por R.

### Una coordenada por tramo

Partimos de los m≤R+1 tramos maximales de etiqueta positiva constante. Están ordenados, son disjuntos y se admite que dos se toquen. Para uno de ellos [a,b) con etiqueta h, escribimos P(t) para los impares antes de t, q(t) para los de [t,t+h) y

    A(t) = 3^q(t) − 2^h,
    C(t) = 2^h x_{t+h} − 3^q(t) x_t,
    R(t) = 2^h (x_{t+h}−x_t) = A(t) x_t + C(t).

A(t) es impar no nulo y |A(t)|≤3^h. Para d pasos arbitrarios con q impares desde un valor z se tiene

    0 ≤ 2^d T^d z − 3^q z ≤ 2^(d−q) 3^q.                       (4)

En efecto, la suma aditiva contiene un término 2^j 3^(q−1−v) por cada impar, donde j es su índice empezando en cero y v los impares anteriores. Se cumple j≤d−q+v. Sumando se obtiene incluso 2^(d−q)(3^q−2^q). En particular C(t)≤3^h.

Sea e el primer índice desde a en que las paridades de x_e y x_{e+h} difieren. Existe, pues una coincidencia de d paridades obligaría a que 2^d dividiera la diferencia inicial no nula. Al restar durante la coincidencia, los términos aditivos se cancelan. Como la diferencia al final es impar,

    e = a + v₂(x_{a+h}−x_a) ≥ b.

La igualdad de las paridades de los dos extremos de cada ventana previa hace constante q(t) para a≤t≤e, incluidos ambos extremos. Y, para todo ese intervalo,

    2^t 3^(n−P(t)) R(t) = 2^a 3^(n−P(a)) R(a).                (5)

Sólo se usarán coordenadas con t≤n. La existencia del desacuerdo y esta identidad están en [DesfaseAfin](DesfaseAfin.lean). El signo de A(t) es libre. Así se incluyen retardos variables que no provienen de un ciclo negativo.

### Cuando una copia dura más de lo previsto

Fijamos por el momento una separación entera d₀≥1. Si dos tramos consecutivos i,j incumplen eᵢ+hᵢ+d₀≤eⱼ+hⱼ, los sustituimos por el tramo de la izquierda prolongado hasta mín(eᵢ,bⱼ), conservando su etiqueta. Sigue siendo válido por la definición de eᵢ. Se pierden a lo sumo d₀+H de los sitios antes cubiertos, pues bⱼ≤eⱼ<eᵢ+d₀+H. Puede ganarse parte del hueco entre ambos. El final real eᵢ de la primera copia sigue siendo el mismo.

Se repite mientras haga falta. El número de tramos baja en uno cada vez. Una entrada que se gana aumenta L−βp y una que se pierde lo disminuye a lo sumo en 1+β. Llamando L',p' a las cantidades finales y m₀ al número inicial,

    L−βp ≤ L'−βp' + (1+β)m₀(d₀+H).                              (6)

Esto resuelve también las copias contiguas o deliberadamente cortadas antes de agotarse. En lo que sigue m es el número de tramos restantes. Con m=0 la estimación es inmediata.

### Normas en los tres lugares

Para cada tramo restante [aᵢ,bᵢ) usamos sus funciones Aᵢ,Cᵢ,Rᵢ. Sea D el producto de los m enteros Aᵢ(aᵢ) y Dᵢ=D/Aᵢ(aᵢ). Son enteros impares, posiblemente negativos. Definimos

    Vᵢ(t) = Dᵢ Rᵢ(t) = D x_t + Dᵢ Cᵢ(t),
    Zᵢ = 2^aᵢ 3^(n−P(aᵢ)) Vᵢ(aᵢ) = 2^bᵢ 3^(n−P(bᵢ)) Vᵢ(bᵢ).

La segunda expresión de Vᵢ vale en el tramo y su extremo por la constancia de q. (5) da la de Zᵢ. Tanto |D| como |Dᵢ Cᵢ| se acotan por K=3^((m+1)H). Las coordenadas son enteras no nulas. Usando x_t<2^(B+t),

    ‖Z‖∞ ≤ 2^(B+4n+2(m+1)H+1).

Tomamos proyecciones en 2 y 3. Para la primera valoración se usa que Dᵢ es impar. Para la segunda basta la divisibilidad visible en aᵢ.

    v₂(Zᵢ) = eᵢ+hᵢ,              v₃(Zᵢ) ≥ n−P(aᵢ).

En infinito usamos Z₁ y Zᵢ−Zᵢ₋₁ para i≥2. Son formas triangulares **fijas**, independientes de los retardos, los denominadores y la separación d₀.

Para la fila i≥2 escribimos u=bᵢ₋₁, d=aᵢ−u, q=P(aᵢ)−P(u) y l=bᵢ−aᵢ. Al extraer 2^u 3^(n−P(aᵢ)) queda

    D (2^d x_{aᵢ}−3^q x_u) + 2^d Dᵢ Cᵢ(aᵢ) − 3^q Dᵢ₋₁ Cᵢ₋₁(u).

Por (4) el módulo es ≤3K·2^(d−q) 3^q. Al multiplicar por las dos normas finitas resulta a lo sumo 3K·2^(−l) (3/2)^q. Para la primera fila se pone u=0 y se emplea la misma expansión sin el último término, añadiendo 3^q D x. Basta el factor adicional 2^B porque x+2≤3·2^B. La estimación también vale si el primer hueco es vacío. Por tanto el producto Π de las 3m normas cumple

    Π ≤ (3K)^m 2^(B−L') (3/2)^p'.                               (7)

Los impares después del último tramo no se usaron. Añadirlos al exponente p' sólo aumenta el lado derecho.

### Elección de la separación y cierre

Tomamos θ=ε/5. Para cada dimensión entre 2 y R+1, el [teorema 2.3](https://arxiv.org/pdf/0907.2098#page=4) con S={∞,2,3} encierra todas las soluciones de Π≤‖Z‖∞^(−θ) en una unión finita de subespacios propios racionales. Fijamos una relación entera no trivial por cada uno. Ahora elegimos d₀ con 2^d₀ mayor que el módulo de todos los coeficientes de esa lista finita. La lista se fijó antes de fusionar porque las formas sólo dependen de la dimensión.

Ningún vector resultante puede estar en esos subespacios. Si una relación usara una sola coordenada sería imposible. Con varias, el coeficiente de la primera no nula tendría que ser divisible por 2^d₀, por las valoraciones crecientes tras (6). Para m=1 basta que el producto de las tres normas de un entero no nulo es al menos uno. Siempre Π≥‖Z‖∞^(−θ).

Si B>n, (3) es inmediata. En otro caso log₂‖Z‖∞≤5n+2(m+1)H+1. Combinando esta cota, (6) y (7) queda (3), ya que m≤m₀≤R+1, H≥1 y todos los términos restantes caben en C H con C dependiente sólo de R,ε. Esta parte del argumento no proporciona un C calculado.

## Cómo se acumula el coste cuando crece el número de cortes

Definimos f(t)=1 en las etiquetas positivas y f(t)=−β·(x_t mod 2) en los huecos. Así Σf=L−βp. Ponemos z=B+H y W_z(n)=Σ_{0≤t<n}1/(z+t). Si s es el número de cortes de c, para cada entero R≥1 y cada ε>0 se cumple

    Σ_{t<n} f(t)/(z+t) ≤ ε W_z(n) + ⌊s/R⌋ + 1 + C,             (8)

con el C de (3). La prueba admite posiciones y tamaños arbitrarios.

Dividimos el recorrido después de cada R cortes, contando el cambio a la etiqueta siguiente en el grupo que termina. Para un grupo que comienza en u, la nueva entrada positiva cabe en B+u bits. Cada prefijo del grupo tiene a lo sumo R cortes. Por (3), la suma de f−ε en ese prefijo es a lo sumo B+u+CH. Con v=z+u+CH se acota por v.

Para cualquier sucesión g con sumas parciales Sⱼ≤v, v>0, una inducción da

    Σ_{i<j} g(i)/(v+i) ≤ 1+(Sⱼ−v)/(v+j) ≤ 1.

En cada paso se usa Sⱼ−v≤0 para aumentar el denominador del resto. Así se cobra una unidad por grupo con denominador z+CH+t. Al volver a z+t el coste extra es a lo sumo C. En efecto f−ε≤1 y la diferencia de las dos sumas de recíprocos es a lo sumo CH/z por cancelación de los términos comunes. Esto demuestra (8).

**Consecuencia para cualquier programa de retardos.** Si s≤M W_z(n) y W_z(n)→∞, entonces

    limsup [Σ f(t)/(z+t)] / W_z(n) ≤ 0.

Se elige ε pequeño y después R grande frente a M antes de hacer crecer n. El tamaño de C no afecta al límite. Las etiquetas positivas pueden elegirse conociendo toda la órbita observada. Si se conserva la distinción entre huecos pares e impares, (3) y (8) cobran una unidad por cada sitio de hueco y β adicional sólo cuando es impar.

## Pasar a las quince fases

Un inicio t es malo a distancia 33 si x_t=x_{t+33} o si los extremos tienen distinta paridad. La [tabla formal de las quince fases](QuinceFases.lean) asegura que una copia exacta de 34 entradas tiene extremos de igual paridad y al menos 21 impares en las 33 entradas anteriores al segundo extremo. Como 3^21>2^33, su valor final es estrictamente mayor. Cada inicio malo abre una ventana incompatible.

Etiquetamos con cero todos los sitios en la unión ampliada U' y con 33 los demás. Cada intervalo [u,u+l) se amplía a la izquierda hasta máx(0,u−33), conservando su extremo derecho. Esta regla también funciona con intervalos vacíos, para los que puede marcar a lo sumo 33 sitios superfluos. Todo sitio malo queda en U'. Hay a lo sumo 2r cortes y a lo sumo 33r sitios adicionales. Cada sitio en U' cuesta a lo sumo 1+β=α. Por tanto (3) da

    (1−ε)n ≤ B + 33C + α(|U|+33r).

Esto prueba (1) eligiendo ε suficientemente pequeño en función de η y luego n suficientemente grande respecto a B+1. Para (2), basta observar que para todo entero k≥1,

    W(U' ∖ U) ≤ k + 33r/k.

Los primeros k sitios cuestan a lo sumo k y los demás a lo sumo 1/k cada uno. Como r≤M W, el peso relativo adicional tiende a cero, haciendo crecer k después del límite en W. Aplicar (8) da (2). Las dos [formas cuantificadas en Lean](UmbralHuecos.lean) usan exactamente el cociente log 2/log 3.

## Un criterio con las posiciones y longitudes

Las sumas de recíprocos se acotan mediante la integral de 1/t. Para z=B+33,

    ln(1+n/z) ≤ W ≤ ln(1+n/(z−1)).

Para cada intervalo completo [u,u+l), su peso es a lo sumo ln(1+l/(z−1+u)). Se obtiene de (2), para 0<η≤λ y los mismos cuantificadores,

    Σ_{(u,l)} ln(1+l/(B+32+u)) ≥ (λ−η) ln(1+n/(B+33)).          (9)

Se pueden usar intervalos superpuestos, pues la suma del lado izquierdo cuenta las superposiciones a favor de la cubierta. En particular, si r≤M W con M>0 fijo y W tiende a infinito,

    liminf máx_{(u,l)} l/(B+32+u) ≥ exp(λ/M)−1.                 (10)

Para demostrarlo se divide (9) por M W, se usa que ln(1+n/z)/W→1 uniformemente en B y finalmente se hace tender η a cero. Para M=1 algún intervalo tiene que llegar asintóticamente a una longitud relativa de al menos 0,879357. Por tanto si todos los intervalos se hacen pequeños respecto de B+32 más su posición inicial, su número dividido por W tiene que tender a infinito. Éste es un criterio que distingue una cubierta de tamaños dispares de otra con un único ancho máximo.

## Evidencia y alcance

| Tramo | Evidencia |
|---|---|
| Término afín y diferencia de potencias | [HuecoAfin](HuecoAfin.lean) |
| Existencia del primer desacuerdo, transporte y cálculo de la fila real | [DesfaseAfin](DesfaseAfin.lean), [FilaHueco](FilaHueco.lean) |
| Definiciones, suma parcial y agrupación | [PrecioLocal](PrecioLocal.lean), [SumaArmonica](SumaArmonica.lean), [AgruparHuecos](AgruparHuecos.lean) |
| Estimaciones con cortes limitados y con masa armónica | [PrecioArmonico](PrecioArmonico.lean) |
| Solapamientos y extremos de las cubiertas | [BordesHuecos](BordesHuecos.lean), [MasaHuecos](MasaHuecos.lean) |
| Consecuencias (1) y (2) | [DensidadHuecos](DensidadHuecos.lean), [UmbralHuecos](UmbralHuecos.lean) |
| Paso a logaritmos y (9) | [RelojHuecos](RelojHuecos.lean), [CrecimientoRelativo](CrecimientoRelativo.lean) |

**Formalización pendiente.** Lean recibe PrecioFijo, que expresa exactamente (3). Se verifican por separado identidades locales y la cota aritmética de una fusión. La selección y fusión de toda la lista, la construcción y estimación global del producto de normas y la aplicación del teorema externo están demostradas por escrito. El corolario asintótico (10) se deduce por escrito de (9). No se deduce una frecuencia mínima de errores individuales para palabras arbitrarias.

Desde esta carpeta, con Mathlib local, los controles se reproducen así.

    python3 -B control_huecos.py --tope 512 --pasos 48 --ancho 9
    python3 -I control_armonico.py --longitud 12
    sh comprobar_huecos.sh

El [control entero](control_huecos.py) usa 512 orígenes y 1022 palabras periódicas de hasta nueve entradas con un desacuerdo forzado al final. Varía los retardos y la separación exigida. En [17918 productos](evidencia_huecos.txt) se cotejaron 98605 filas, 49933 con coordenada negativa, y 92512 fusiones. En una misma operación se puede prolongar la copia anterior y perder parte de la siguiente. Se ensayaron separaciones pequeñas para comprobar las identidades, sin estimar el d₀ del teorema. Costó 3,02 s y 13136 KiB.

El [control de las sumas](control_armonico.py) usa enteros tras eliminar los denominadores comunes. Se comprobaron [531441 palabras de cargos, 12558 cubiertas y 15288 desplazamientos](evidencia_armonico.txt), incluidas 6006 cubiertas con solapamiento. El alfabeto de ensayo toma −3/5, 0 y 1 para verificar la suma parcial general. El valor teórico de β se conserva exacto en Lean. Costó 2,30 s y 12088 KiB.

La [reproducción de la cadena](comprobar_huecos.sh) con Lean 4.32.2 y Mathlib local partió de una carpeta de compilación vacía. Tardó 237,80 s con 5116576 KiB de máximo residente por proceso. Se cotejaron las [41 consultas de axiomas](axiomas_huecos.txt) de los trece módulos nuevos y los enunciados, sin `sorryAx`. La segunda revisión con `LEAN_NUM_THREADS=1 leanchecker --verbose` tardó 59,06 s con 2330400 KiB. Reutiliza el núcleo de Lean.

## Siguiente problema

El paso a [períodos elegidos localmente](REPETICIONES_CAMALEONAS.md) ya descuenta los últimos h sitios de cada pieza y permite cortar la vuelta en su mínimo. Queda medir qué parte de las repeticiones de una órbita puede concentrarse donde la altura crece exponencialmente.
