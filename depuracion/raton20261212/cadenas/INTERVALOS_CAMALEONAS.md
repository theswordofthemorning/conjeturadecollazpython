# Camaleonas · Dónde pueden agruparse los tropiezos

13-12-2026 · [Camaleonas](../CAMALEONAS.md) · [Ratón](../RATON.md) · [Separación de dos órbitas](SUBESPACIOS_CAMALEONAS.md)

## Resultado para las mezclas

Usamos T(z)=z/2 si z es par y T(z)=(3z+1)/2 si es impar. La órbita observada empieza en un entero positivo x<2^B y se sigue después de llegar a 1. Los referentes son las quince fases de los ciclos de −1, −5 y −17 bajo el mismo atajo.

Leemos N=n+33 paridades de entrada, en los índices 0,…,N−1. Hay n ventanas de 34 entradas. Una ventana es incompatible si no coincide con ninguna de las quince palabras de 34 bits. Una marca es un índice de entrada. Se exige que cada ventana incompatible contenga alguna marca. Se pueden poner marcas en cada cambio de fantasma o fase de una imitación por tramos y en cada error de copia. También se puede elegir directamente el mejor conjunto de marcas.

**Para cada r fijo, si las marcas caben en r intervalos de longitud total D, entonces**

    n ≤ 33(D+33r) + Aᵣ(B+33).                                  (1)

Se suman las longitudes enteras de los intervalos, contando las superposiciones. Pueden elegirse después de ver el recorrido. Aᵣ no depende del origen, la colocación ni la cantidad de marcas. Si N/(B+33) tiende a infinito, el límite inferior de D/N es al menos 1/33 para cada r fijo. Los tropiezos dentro de los intervalos pueden ser tan frecuentes como se quiera.

**A escala variable**, si se cubren las marcas con m intervalos de L entradas, para cada entero a≥1 existe Eₐ uniforme tal que, con k=⌊n/2⌋,

    a ⌊log₂(k/(B+L+66))⌋ ≤ m+Eₐ                              (2)

cuando k≥B+L+66. Por tanto m/ln(N/(B+L)) tiende a infinito cuando N/(B+L) tiende a infinito. Una cubierta óptima también obedece la cota. No se calcula Aᵣ ni Eₐ.

**Qué mide.** En las primeras 70 entradas del 27 bastan dos sitios para tocar cada ventana incompatible de 34. En cambio, para escribir todas esas paridades usando tramos exactos hacen falta [17 tramos](../CAMALEONAS.md). Una marca puede tocar hasta 34 ventanas. Hacer que las ventanas queden tocadas es una condición necesaria muy débil para una descomposición concreta por tramos.

La prueba usa el [teorema 2.3 de Schlickewei en la exposición de Bilu](https://arxiv.org/pdf/0907.2098#page=4). Se presenta por escrito con partes verificadas en Lean. Para (1) y (2) no se usa Rhin, abc ni LBH. Siguen abiertos el control de imitaciones dispersas con suficientes cambios, la exclusión de ciclos no triviales y la divergencia.

## Dos órbitas con pesos próximos

Sean x,y positivos menores que 2^B, x_t=T^t x, y_t=T^t y y x_N≠y_N. Sea S el conjunto de t en [0,N) con paridades distintas, s=|S|. P(t) y Q(t) cuentan los impares de las dos órbitas antes de t. Tomamos cualquier cota H para |Q(t)−P(t)| en 0≤t≤N. Siempre sirve H=s. Para y=T^h x sirve H=h, pues al desplazar una suma de t bits se pierden y añaden a lo sumo h unidades.

**Proposición de concentración.** Para todo r fijo existe un entero Kᵣ tal que, si N≥16B y S está cubierto por r intervalos de longitud total D≤N/32, entonces

    N < Kᵣ(H+1).                                               (3)

La constante es uniforme en el ancho de los intervalos. La novedad respecto de la [prueba para s fijo](SUBESPACIOS_CAMALEONAS.md#fijar-primero-el-número-de-discrepancias) es que tanto s como H pueden crecer. El paso difícil consiste en convertir formas cuyos coeficientes cambian con H en una sola familia fija.

### Elegir las coordenadas

Si falla (3), para el mismo r hay una sucesión de casos con N/(H+1) tendiendo a infinito. En particular N crece y H=o(N). Se intersecan los intervalos con [0,N), se unen los que se solapan, se descartan los que no contienen discrepancias y se recortan para que cada uno empiece en una discrepancia. Extrayendo una subsucesión se fija cuántos quedan y los cocientes de todos sus inicios por N tienen límite. Se agrupan los de igual límite. Se añaden las posiciones 0 y N como intervalos de longitud cero, también para agruparlas.

De cada grupo se elige su primera posición. Son 0 = t₀ < t₁ < … < tₘ, con m≤r+1 fijo, tₘ/N→1 y separaciones ≥δN para algún δ>0. Cada tᵢ<N con i≥1 es una discrepancia. El grupo de 0 puede incluir una discrepancia inicial o varias cercanas. El de N puede empezar justo antes de N.

Para el tramo [u,t)=[tᵢ₋₁,tᵢ) sea dᵢ el número de entradas desde u hasta el último índice cubierto en ese tramo, incluido, o cero si no hay ninguno. Así coinciden las paridades en [u+dᵢ,t). Se tiene

    D' = Σ dᵢ ≤ D+o(N).

En cada grupo sólo se añaden huecos anteriores al último inicio, de longitud total a lo sumo la distancia del primer inicio al último, que es o(N). Los intervalos disjuntos anteriores no invaden el grupo siguiente. Hay un número fijo de grupos. En particular D' puede exceder N/32 en o(N), detalle que se absorbe en el factor C de abajo.

### Producto con direcciones variables

Con Pᵢ=P(tᵢ), Qᵢ=Q(tᵢ), Δᵢ=Qᵢ−Pᵢ y p=Pₘ tomamos

    Zᵢ = 2^tᵢ 3^(N−Pᵢ) (x_{tᵢ}−y_{tᵢ}),       rᵢ = 3^Δᵢ.

Estas coordenadas enteras son no nulas, de módulo ≤2^(5N). En 2 y 3 se usan las proyecciones. La valoración en 2 es tᵢ salvo quizá en N, donde es al menos N. La norma en 3 es a lo sumo 3^(−N+Pᵢ₋₁+dᵢ) por el sufijo común.

En infinito usamos las [cuatro reglas de las formas reales](SUBESPACIOS_CAMALEONAS.md#las-formas-reales), con rᵢ en lugar de wᵢ. Se fija en otra subsucesión qué direcciones son iguales. En cada fila se toma Zᵢ, una diferencia de dos coordenadas o, al comenzar una tercera o posterior racha, con j justo antes de la racha anterior,

    Lᵢ = (rᵢ₋₁−rⱼ) Zᵢ − (rᵢ−rⱼ) Zᵢ₋₁ + (rᵢ−rᵢ₋₁) Zⱼ.

En la estimación real anterior sólo se necesita el límite H de la diferencia de pesos en cada instante. En particular los incrementos de Y se acotan por 3^H veces el mismo máximo que los de X, aunque haya muchas discrepancias. La diagonal de cada fila es distinta de cero. El coste inicial se cobra dos veces como máximo y las pérdidas de las rachas se suman telescópicamente igual que antes. Para el producto A de las normas en los tres lugares resulta

    A ≤ C 2^(2B) 3^D (3/4)^p,
    C = [8 · 3^(4H) (N+1)]^m 3^max(0,D'−D) = 2^o(N).

Todavía no se puede aplicar el teorema porque los coeficientes varían. Primero reservamos margen para ampliar el sistema. Para N suficientemente grande se tiene C^640≤2^N y 128tₘ≥127N. Por positividad, tₘ<B+2p. De 3^5≤2^8 y 3^5·2²≤4^5 se obtiene

    A^640 · 2^(5N) ≤ 2^(N+1280B+1024D+5N−256p) ≤ 1.            (4)

En efecto, 1280B≤80N, 1024D≤32N y 256p>119N. La [comprobación racional](AhorroIntervalos.lean) mantiene el 1/32 sin redondear logaritmos.

### Convertir los coeficientes en coordenadas

Para cada vector α de m enteros no negativos consideramos la sucesión Eα=Σ αᵢΔᵢ. Por extracción diagonal para las parejas de vectores, cada diferencia Eα−Eβ queda constante o tiende en valor absoluto a infinito. Esto es posible porque son sucesiones de enteros. Las igualdades constantes se entienden desde algún índice en adelante. Declaramos equivalentes los exponentes con diferencia constante. Las traslaciones por cualquier Δᵢ preservan esta equivalencia.

Sea F(l) el número de clases representadas en la caja 0≤αᵢ<l. Como 1≤F(l)≤l^m, existe l≥1 con

    2048m [F(l+1)−F(l)] ≤ F(l).                               (5)

En caso contrario el crecimiento sería al menos geométrico de razón 1+1/(2048m), imposible. Esto está probado en [PotenciasIntervalos](PotenciasIntervalos.lean). Sólo se necesitan las dos cajas elegidas a partir de ahora.

Se elige un representante por clase de la caja pequeña y se conservan al ampliar a la grande. Sean F⊆G esos conjuntos, f=|F| y g=|G|. Al trasladar Eα por Δⱼ para α∈F obtenemos Eβ+c con β∈G y c un entero fijo, pues α más el vector unitario j sigue en la caja grande. Tomamos W=mlH y el vector entero de mg coordenadas

    Vᵢβ = 3^(W+Eβ) Zᵢ,        1≤i≤m, β∈G.

Se cumple 0≤W+Eβ≤2mlH=o(N), luego ‖V‖∞≤2^(6N) finalmente. En 2 y 3 seguimos tomando todas las proyecciones. En infinito construimos mf formas. Para cada α∈F y cada i expresamos en las nuevas coordenadas

    3^(W+Eα) Lᵢ(Z).

Cada monomio con coeficiente rⱼ se convierte en 3^c veces una sola coordenada de V. Un término sin rⱼ usa la propia clase α. Por tanto los coeficientes son racionales **fijos**, incluidos los posibles exponentes c negativos.

**Independencia.** Si hubiera una relación, tomamos el mayor i con alguna fila de coeficiente no nulo. Restringimos las variables al bloque i y sustituimos en él las potencias 3^(W+Eβ). La triangularidad deja el coeficiente diagonal de Lᵢ, no nulo en cada caso, por una combinación fija no trivial de las potencias de la caja pequeña. Tras quitar denominadores esa combinación no puede anularse finalmente. Al dividir por la menor potencia presente, el primer coeficiente tendría que ser divisible por una potencia de 3 que tiende a infinito. El argumento vale aunque cambie el orden de los exponentes. Se completan las mf filas a una base de mg formas con m(g−f) proyecciones fijas.

**Producto ampliado.** Se emparejan las formas interiores con las proyecciones en los dos lugares finitos del mismo (i,α). El factor 3^(W+Eα) se cancela exactamente entre infinito y 3. Las proyecciones reales añadidas cuestan cada una a lo sumo 2^(6N). Las proyecciones finitas sobrantes tienen norma ≤1 porque todas las coordenadas son enteras. No hace falta que las proyecciones reales añadidas sean las de las clases sobrantes. Por (4) y (5), el producto Z de la ampliación cumple

    Z ≤ A^f (2^(6N))^(m(g−f)),       Z^1280 · 2^(6N) ≤ 1.      (6)

Para la segunda desigualdad basta 7680m(g−f)+6≤10f, consecuencia de (5) y f≥1. La [deducción exacta](AhorroIntervalos.lean) sólo usa potencias enteras.

### Excluir los subespacios

Aplicamos el [teorema 2.3](https://arxiv.org/pdf/0907.2098#page=4) con S={∞,2,3} y ε=1/1280, pues (6) da Z≤‖V‖∞^(−1/1280). Si la dimensión es uno basta el producto de las tres normas de un entero no nulo, que es al menos uno. En otro caso, entre los finitos subespacios propios uno contendría infinitos vectores V. Existiría una relación entera fija no trivial en esa subsucesión.

Agrupemos por i. Los coeficientes resultantes de Zᵢ son sumas de la forma Σ cᵢβ 3^(W+Eβ). Cada fila no trivial da un entero no nulo por la separación en 3 ya utilizada. Su módulo es ≤2^o(N). Tomamos la primera de esas filas. Si es única no puede dar una relación. Si hay otra, su índice tᵢ es anterior a N y la valoración en 2 de Zᵢ es exactamente tᵢ. Las filas siguientes tienen valoración en 2 al menos tᵢ+δN, luego el primer coeficiente debe tener módulo ≥2^⌊δN⌋, contradicción. Los [dos argumentos de divisibilidad](DosValoraciones.lean) admiten signos absorbidos en los coeficientes de cada fila.

Esto demuestra (3). No comprueba de manera efectiva el tamaño de Kᵣ.

## De la concentración a las mezclas

### Sitios malos a distancia h

Llamamos malo en la órbita de x al sitio t donde x_t y x_{t+h} tienen paridad distinta o son iguales. Sean J, D y r una cubierta de los sitios malos en [0,n), su longitud total y el número de intervalos. Por (3),

    n ≤ 33D + (16+Kᵣ)(B+h).                                    (7)

En efecto, fijamos k=32D+16(B+h)+Kᵣ(h+1). Si k≤n, x_k y x_{k+h} deben ser iguales. De lo contrario se aplica (3) a los orígenes x y x_h, que caben en B+h bits, sobre k pasos con H=h. Resultaría k<Kᵣ(h+1). Tras la reunión todos los sitios son malos, así que n−k≤D. Si k>n ya hay cota. En ambos casos se usa B≥1.

Una ventana de 34 entradas que copia una fase de los tres fantasmas tiene extremos de igual paridad. En las primeras 33 entradas hay 33, 22 o 21 impares según el ciclo. Como 3^21>2^33, el valor al otro extremo crece estrictamente. Por tanto ningún sitio malo a distancia 33 puede comenzar una de esas copias. Si un intervalo de marcas es [u,u+l), todo inicio de ventana que lo toca está en [máx(0,u−33),máx(0,u−33)+l+33). La nueva cubierta cuesta a lo sumo D+33r y cubre los sitios malos. (7) da (1) con Aᵣ=16+Kᵣ.

Para una concatenación exacta, cada ventana incompatible atraviesa algún cambio de tramo. Basta marcar la primera entrada del nuevo tramo. La argumentación sólo exige que cada ventana incompatible toque una marca. No obliga a fijar qué fase se utiliza en las otras ventanas.

### Cualquier palabra ascendente

Si w es una palabra periódica de período h con q impares por vuelta y 3^q≥2^h, y r intervalos de longitud total D cubren las entradas que difieren de w en [0,N), se tiene

    N ≤ 33D + (33r+17+Kᵣ)(B+h).                                (8)

Basta ensanchar los intervalos h sitios hacia la izquierda. En [0,N−h) cubren los sitios malos a distancia h. Una ventana sin error de h+1 entradas tendría extremos de igual paridad y no podría volver al mismo valor. Por (7) con n=N−h sale (8). Para N<h es inmediata. La [otra deducción en Lean](FantasmasIntervalos.lean) trata la cola tras el primer retorno por separado.

### Contar intervalos del mismo ancho

Para dos órbitas como en (3), sea m el número de intervalos de ancho L≥1 que cubren S. No hay restricción sobre N ni H. Entonces, para cada entero a≥1 existe una constante Eₐ tal que

    a ⌊log₂(N/(B+L))⌋ ≤ m+Eₐ,                   N≥B+L.          (9)

Primero se fija r≥1. Si hay a lo sumo r intervalos, s≤rL y D≤rL. De (3) con H=s se obtiene N+L<16(B+CᵣL) con Cᵣ=(32+Kᵣ)(r+1)+1. En efecto, si se invierte la desigualdad, N≥16B, N≥32rL y N≥Kᵣ(rL+1), una contradicción.

Se toma un bloque de t=16(B+CᵣL) pasos. El prefijo de t−L pasos de un bloque completo consume al menos r intervalos. Los que empiezan antes de t−L ya no alcanzan el bloque siguiente. Se pueden trasladar los inicios restantes al origen del nuevo bloque, truncando por cero. Así se evita contar dos veces lo que atraviesa un borde. Como el número de bits aumenta a lo sumo en t, iterar da

    N ≤ 17^(⌊m/r⌋+1) (B+CᵣL).

Tomando r=6a, dividiendo por B+L y usando 17≤2^5 se obtiene (9). En particular la exigencia de cubrir las discrepancias con intervalos funciona incluso cuando L crece.

Para un ciclo positivo de período mínimo n que evita 1, bajo la [cota de Rhin](../ciclos/OchentaDos.lean), en **todo giro propio** la distancia medida en intervalos verifica

    a ⌊log₂(n/L)⌋ ≤ m+E'ₐ,                      n≥L.          (10)

La comparación se hace en una vuelta linealizada. Al mover ambas fases al mínimo, cada intervalo puede partirse en dos. Como s≤mL, ambas fases caben en 16(2m+82)L bits por la [reducción al mínimo](GirarIntervalos.lean). Con r=12a y S=2m+82 resulta n/L≤17^(⌊S/r⌋+1)(16S+Cᵣ). Se absorbe el último factor por 16S+Cᵣ≤(16r+Cᵣ)(⌊S/r⌋+1) y u+1≤2^u. Si los intervalos se toman circulares se pueden partir antes de empezar y duplicar la pendiente.

Para patrones periódicos arbitrarios se obtiene la misma alternativa de [coincidencia de la cola](SUBESPACIOS_CAMALEONAS.md#patrones-de-período-variable) y cota de los errores, sustituyendo la cantidad de errores por el número de intervalos y B+h por B+h+L. Si ya hay retorno, un error por vuelta permite elegir errores separados al menos L y a lo sumo h+L, tomando cada ⌊L/h⌋+1 vueltas.

Finalmente, para cubrir los sitios malos de (7) en [0,n) con intervalos de ancho L, usamos k=⌊n/2⌋. Si no hay reunión en k, (9) se aplica a x y x_h con B+h bits. Si la hay, todos los últimos k sitios son malos y hacen falta al menos ⌊k/L⌋ intervalos. Como a⌊log₂ u⌋≤u+a² para u≥1, también vale la cota con un error aditivo que sólo depende de a. Para las marcas se toma h=33 y se aumenta el ancho de L a L+33. Así se obtiene exactamente (2).

## Evidencia y límites

La prueba de (3), llamada **ConcentracionPesos** en Lean, está escrita aquí. Lean recibe esa proposición como argumento. Quedan por formalizar la extracción de subsucesiones, la estimación real y el ensamblaje de las formas hasta aplicar el teorema de Schlickewei. También se recibe CotaRhin sólo para (10). Ninguna de esas premisas aparece como axioma añadido al núcleo.

| Tramo | Comprobación |
|---|---|
| (4), (5) y (6) bajo sus hipótesis aritméticas | [AhorroIntervalos](AhorroIntervalos.lean), [PotenciasIntervalos](PotenciasIntervalos.lean) |
| Exclusión de relaciones por las dos valoraciones | [SumaSeparada](SumaSeparada.lean), [DosValoraciones](DosValoraciones.lean) |
| Balance del desplazamiento y reducción a la cuenta total | [DesfaseIntervalos](DesfaseIntervalos.lean) |
| (9) y (10) | [IntervalosCortos](IntervalosCortos.lean), [AcumularIntervalos](AcumularIntervalos.lean), [EscalasIntervalos](EscalasIntervalos.lean), [GirarIntervalos](GirarIntervalos.lean), [CiclosIntervalos](CiclosIntervalos.lean) |
| Plantillas, reuniones y (8) | [PeriodosIntervalos](PeriodosIntervalos.lean), [PatronIntervalos](PatronIntervalos.lean), [EnsancheIntervalos](EnsancheIntervalos.lean), [FantasmasIntervalos](FantasmasIntervalos.lean) |
| (7), las quince fases y (1) y (2) | [VentanasLocales](VentanasLocales.lean), [QuinceFases](QuinceFases.lean), [MezclaIntervalos](MezclaIntervalos.lean) |

Desde esta carpeta se ejecutan los controles numéricos y la [cadena de Lean](comprobar_intervalos.sh) con Mathlib local.

    python3 -B control_intervalos.py --bits 11 --lado 3 --tramo 15
    python3 -B control_mezcla.py --tope 4096 --pasos 128
    sh comprobar_intervalos.sh

El [control de formas](control_intervalos.py) usa exponentes a·u+b·u²+c con u=13 y 17. Construye órbitas mediante la inversión modular de palabras, cambia los tramos comunes y compara matrices racionales. Las 24 parejas de matrices fueron idénticas al cambiar u y los 48 sistemas completados por proyecciones tuvieron rango completo hasta dimensión 290. Se cotejan el producto por tramos y la cancelación exacta en 3. Las cajas de lado hasta tres son ensayos de las identidades. No se exige en ellas (5), ni que los orígenes fabricados satisfagan N≥16B. El mismo control compara cubiertas óptimas con todos los inicios posibles y coteja 294912 cortes y giros sobre máscaras de once bits. [Salida](evidencia_intervalos.txt) en 3,54 s y 14528 KiB.

El [control de las fases](control_mezcla.py) recorre los orígenes del 1 al 4096, quince copias puras y 1350 palabras con dos fases, a 128 entradas. Sobre 518795 ventanas, 103387 copian alguna fase y 415408 son incompatibles. Los 307277 sitios malos están entre las incompatibles. El caso del 27 se cuenta aparte. [Salida](evidencia_mezcla.txt) en 1,13 s y 13508 KiB. Estos controles no estiman las constantes.

Con Lean 4.32.2 y los paquetes de Mathlib instalados, la compilación de la cadena local desde una carpeta temporal vacía y el cotejo de las [33 consultas de axiomas](axiomas_intervalos.txt) tardaron 204,15 s con 5116168 KiB de máximo residente por proceso. La tabla de las fases no usa axiomas. No aparece `sorryAx`. Una segunda revisión de los diecisiete módulos nuevos con `LEAN_NUM_THREADS=1 leanchecker --verbose` costó 77,68 s y 2328704 KiB. Reutiliza el núcleo de Lean.

## Continuación

La [estimación por el coste de los huecos](HUECOS_CAMALEONAS.md) eleva el límite inferior de la fracción cubierta de 1/33 a log₃ 2 para una cantidad fija de intervalos en las mezclas. Permite además una cantidad proporcional al logaritmo de la longitud relativa al medir el peso por posición. La prueba para dos órbitas independientes de esta ficha sigue aplicándose sin exigir un desplazamiento entre ellas.
