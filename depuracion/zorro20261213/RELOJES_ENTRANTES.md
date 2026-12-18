# Ratón, Leonas, Cigarras y Vicuñas · Alinear los relojes de todos los visitantes

17 de diciembre de 2026 · C271, B262 y A261 · [Reserva de la primera hoja](RESERVA_FIJA.md) · [Un prefijo impar común](PREFIJO_IMPAR.md)

## C271 · Un encuentro después de la racha

Para impedir enlaces por hojas posteriores hay que excluir visitantes que no hayan leído la primera. En positivos usar T par a/2 e impar (3a+1)/2, incluso tras 1. Las fechas empiezan en cero. El lema trata reuniones físicas. Más adelante se impondrá que el visitante sea un lado de la red.

Sean Xᵢ=Tⁱx y uᵢ el número de entradas impares en las primeras i de x. Para cualquier comienzo z escribir

    Lᵢ(z)=3^(uᵢ(z))/2^i,     mᵢ(z)=Σ_{0≤r<i, Tʳz par} 1/Lᵣ(z),
    Tⁱz+1 = Lᵢ(z) (z+1+mᵢ(z)).                                                (1)

En efecto el paso impar multiplica el valor más uno por 3/2 y el par le suma uno antes de dividirlo por dos. Suprimir el argumento en x.

Sea R=ν₂(x+1)≥1 y supongamos que T^J A=Xᵢ con R≤i≤h, 0≤J≤h y

    Lᵢ>6/5,     mᵢ<1/2,     A+2^J ≤ 6(x+1)/5.                               (2)

Al invertir desde Xᵢ los últimos k pasos de A, llamar bₖ a su número de impares y λₖ=Lᵢ·2^k/3^bₖ. **Detenerse en el primer K con λ_K≤6/5**. El desfase que separa los casos es d=K−i. La fecha J−i del visitante original puede ser distinta. Poner C=T^(J−K)A y λ=λ_K.

* Si d≥0, existen enteros q,g≥0 y M con |M|≤4h·3^g tales que

      λ=2^d/3^q,    T^d C=T^(J−i) A=B=3^g(x+1)−M,
      u_d(C)=q+g.

  Si d>0 entonces g>0. Si d=0 entonces q=g=0. Se cumple M≥1 cuando 3^g mᵢ<1.
* Si d<0 poner a=−d. Hay un entero 0≤b<a con λ=3^b/2^a. Sea j=uₐ−b. Entonces

      |C+1−(Xₐ+1)/3^j| ≤ 4h.

  Para a≤R resulta C=3^b(x+1)/2^a−M con 1≤M≤4h.

La información que se conserva es una palabra inicial de d pasos cuando d≥0 y una lista de longitud O(h) alrededor de un valor explícito cuando d<0. Los dos números que llegan al encuentro tienen el mismo origen x que fija las condiciones de la tabla.

## B262 · Pasar al mismo reloj

Por la [fórmula afín ordinaria](RELOJ_SEIS_QUINTOS.md#3-muchas-palabras-protegidas-del-mismo-peso), T^J A≤L_J(A)(A+2^J). Como Xᵢ≥Lᵢ x, para emplear exactamente x+1 en el denominador conviene usar (1). Se tiene 1+m_J(A)≤2^J por inducción, pues cada sumando de m_J es ≤2^r. Así

    λ_J = Lᵢ/L_J(A) ≤ (A+2^J)/(x+1) ≤ 6/5.

La primera entrada existe y sólo se da por una inversión impar. Por ello 4/5<λ≤6/5. En el tramo de K pasos desde C, la pendiente de los primeros r pasos es λ_(K−r)/λ. En consecuencia m_K(C)≤K, pues para r≥1 el denominador de cada término es mayor que uno. La identidad

    C+1=λ(x+1+mᵢ)−m_K(C)                                                       (3)

da inmediatamente la segunda fila, por (1) en a y 0≤mₐ≤mᵢ. Los límites de b se siguen de 4/5<3^b/2^a≤6/5. Si a≤R se tiene mₐ=0 y el término principal es entero. Como λmᵢ<1 la corrección entera M es positiva.

En la primera fila λᵢ es 3^g con g=uᵢ−bᵢ. Si i<K es mayor que 6/5. Para i=K sólo cabe uno. De λ=2^d/3^q se obtiene q=b_K−uᵢ≥0. Quedan b_K−bᵢ=q+g impares en los primeros d pasos desde C. Ahora

    B+1=3^g(x+1+mᵢ)−mᵢ(B),      mᵢ(B)≤5h·3^g/4.

La segunda cota usa λ_(i−r)>4/5 para todas las posiciones. Esto prueba lo anunciado.

### Los casos con M pequeño

En d≥0 y 1≤M≤2^g, proyectar B sobre 21·3^g−M cuando x=81p+20. Es entero ≥20 y su valor más uno es ≤21·3^g. Se aplican exactamente las [inversiones de C269 después de retirar la racha](RESERVA_FIJA.md#antes-y-en-la-frontera) a los J−i pasos desde A. La prueba sólo necesita estas dos cotas y que la parte restante sea 81p·3^g. Si J=i y A=B, el tamaño obliga a g=0, M=1 y A=x. Para J>i y otro lado de la red con p<N≤2p, p=3^89 n, se obtiene la misma colección de clases de suma menor que 1/2. Se usa **una sola** colección porque en la frontera q=93 se tomaron ya todos los pares (entero proyectado, profundidad) en los rangos de C269. La pendiente al terminar es λ_J, menor que 33/16. La primera entrada posterior a q=93 de aquella prueba puede diferir de K.

### Los demás casos y la evaluación negativa

En d≥0 con M>2^g mirar B en paralelo con x desde cero. En d<0 con a≤R/2 mirar C en paralelo con Xₐ. En cada caso anotar el entero j que va variando con el tiempo sincronizado, inicialmente −g o a−b, respectivamente. Cada nueva entrada suma la paridad de x y resta la del visitante. **En la fecha i de x, j debe ser cero** por la definición de bₖ y los pesos de los dos tramos. Esta exigencia viene de la elección del desfase en la visita real.

Comenzar en −M y aplicar las ramas ordinarias, extendidas a enteros negativos, durante R o R−a pasos respectivamente. Si se llega a −n y se han dado e pasos pares, en la fecha R de x el visitante vale

    (X_R+1)/3^j − n,        j=e−g   o bien   j=e+a−b.                           (4)

La paridad se conserva al retirar el término con x+1 mientras queden cifras binarias de la racha. La magnitud n sigue las reglas m/2 en par y (3m−1)/2 en impar. [RelojesEntrantes.quitar](RelojesEntrantes.lean) comprueba el paso individual.

Si n=1, necesariamente M≤2^e porque la rama impar no disminuye la magnitud. Por tanto j>0 en ambos casos. **Todos los visitantes que den el mismo j quedan representados por un solo valor** (X_R+1)/3^j−1. El coste de excluirlo se paga una vez. Si n>1 y M crece a lo sumo como una potencia fija de h, el prefijo largo da muchos pares.

En detalle, si R=⌈h^(24/25)⌉, para toda h suficientemente grande se consumen al menos

    D=⌊(7/5) log₂ h⌋

pares en R/2 pasos redondeados hacia arriba siempre que n>1 al final. En el paso t la magnitud es ≤(3/2)^t M. Al ser mayor que uno, una racha impar de longitud l exige 2^l divisor de la magnitud menos uno. El siguiente par se consume a más tardar en (8/5)t+log₂ M+1 pues log₂(3/2)<3/5. Tras D repeticiones se necesitan a lo sumo O((1+log h)(8/5)^D)=o(R) fechas, ya que 8^35<5^35·2^24. Para usar esta estimación se puede suponer que aún no se tuvieron D pares y llegar a una contradicción. La magnitud uno queda fija. No se presupone convergencia de las órbitas negativas.

[Lean parcial](RelojesEntrantes.lean) verifica el cruce, las cotas de proyección, la evolución de la magnitud, la condición necesaria para n=1 y las comparaciones de constantes. [Axiomas](evidencia_lean_relojes_entrantes.txt). La sincronización y el argumento asintótico son escritos.

## A261 · Invertir sin suponer iguales las fechas

El [control](control_relojes_entrantes.py) usa N=2^(h+1), orígenes x=81p+20 de la parte 7N/8≤p<N y una racha exacta de R impares, un par y al menos el número de impares adicionales indicado. Toma los primeros índices de cada clase hasta el tope de la orden. Para cada i que cumple (2) invierte ambas ramas hasta J=h, conservando todos los A<81N distintos de x. Descuenta aparte los que no son lados del corte. Recalcula por paridades las dos pendientes, el desfase, los restos y el valor de (4) cuando corresponde.

En cinco grupos hay 45160 coincidencias con multiplicidad de fechas, 550 desde otros lados. En particular

    T^19(74431487)=226340930=T^14(62801567).

Aquí R=10 y d=−5. En fechas 10 y 5 se obtienen 4292094662 y 476899406, cuyos valores más uno están en razón nueve. El segundo origen es 8 módulo 9, ajeno a la red. En estos grupos las 550 lecturas físicas de lados caen en la proyección en 20. La muestra no obliga a ello en otras alturas. Se comprueba por separado el traslado desde −M para 44000 pares de magnitud y longitud, incluidos los que no llegan a −1. [Evidencia](evidencia_relojes_entrantes.txt).

Desde esta carpeta se reproduce con

```sh
lean --version
lean RelojesEntrantes.lean
python3 -B control_relojes_entrantes.py --alturas 21 --racha 3 --cantidad 320 --unos 1
python3 -B control_relojes_entrantes.py --alturas 19 24 --racha 10 --cantidad 96 --unos 1
python3 -B control_relojes_entrantes.py --alturas 23 27 --racha 8 --cantidad 24 --unos 7
```
