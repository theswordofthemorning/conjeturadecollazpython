# Ratón, Leonas, Cigarras y Vicuñas · Longitud total de cadenas elegidas

17 de diciembre de 2026 · C215, B206 y A205 · [Llegadas](PESO_LLEGADA.md) · [Densidad anterior](DENSIDAD_CIRCUITOS.md) · [Evidencia](evidencia_limite_cadenas.txt)

Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. En la [red P,D,R,V](RED_FINITA.md) hasta M, cada componente de mínimo mayor que 1 contiene una [cadena abierta](CADENA_TECHO.md) de terminales del emparejamiento. Contar sus nodos, incluido el mínimo. Su número de flechas es uno menos. Los demás terminales están en circuitos de flechas de precios ≤M. En la componente de 1 todos los terminales mayores que 1 están en circuitos activos.

Sea A(X,M) la cantidad de terminales 1<x≤X sin circuito activo. Sea Q(M,r) el máximo de la suma de longitudes en nodos de hasta r cadenas abiertas a techo M. Poner p=log₃ 2, β=H₂(p), α=(1+β)/2, δ=1−α y E(X)=X^α/√ln X. Para enteros M≥X≥2 y 1≤r≤M, con constantes absolutas,

    A(X,M) = O(X²/M + E(X)),
    Q(M,r) = O(√(Mr) (1+ln(M/r))^(1/4) + E(M)).

La elección de las cadenas puede depender de la red completa. Las cotas son incondicionales.

## Una clasificación que sirve para ambas sumas

Tomar N=2ʰ, h≥1, hasta X para A y hasta M para Q. Trabajar con los terminales de interés en [N,2N), extendiendo las cotas superiores a toda la octava. Fijar Y=⌊N^(189/200)⌋. Una entrada de evento de índice n vale 36n+26 o 108n+80, y su precio es cₙ=24n+17. La fecha i es la de la entrada en Tⁱ(x), dos pasos antes de la visita a 27n+20.

**Primera marca exterior antes de h.** Exigir cₙ>M. Para A, la entrada supera M, de modo que la ganancia excede M/(3N). El [cruce](CRUCE_ADITIVO.md) da O(N²/M) orígenes.

Para Q hay a lo sumo r índices distintos por el [detector de componente](DETECTOR_TECHO.md). Se pueden usar 2r objetivos en la cota de [llegadas](PESO_LLEGADA.md) con K=M/N. Si N≥r, entonces

    ln K + log⁺(N/(2Kr)) ≤ ln(M/r).

Queda O(N√(r/M) (1+ln(M/r))^(1/4)) por octava. Las de N<r suman O(r) directamente, absorbido por √(Mr).

**Sin tal marca y con Tʰ(x)>Y.** Se aplica el [cálculo de entropía](DENSIDAD_CIRCUITOS.md) con η=H₂(189p/200)<0,974<α. El coste es O(N^η).

**Sin tal marca y con Tʰ(x)≤Y.** Hay caída estricta. Al faltar el circuito, el [testigo del máximo](RECORD_FUENTE.md) da un índice n con x<cₙ≤M y entrada antes de h. Ese mismo n es primera marca exterior bajo cₙ−1 desde algún m≤Y. Agrupar en KN<cₙ≤2KN con K=2ʲ, j≥0. El [bosque de eventos](DENSIDAD_CIRCUITOS.md) con W=h+j+4 da a lo sumo

    O((KN)^β / (ln(KN))^(3/2))

índices, pues Y·O(W²) se absorbe por 189/200<β. Cada uno ofrece dos objetivos mayores que KN. Con R el número de objetivos, omitir las franjas vacías y usar 1+ln K+log⁺(N/(KR))=O(ln(KN)). La cota de llegadas da

    O(√(NR/K) (ln(KN))^(1/4)) = O(N^α K^(−δ) / √ln(KN)).

La suma en K converge por δ>0. Las sumas en N son geométricas salvo el divisor √ln N, que se conserva separando las octavas en la mitad del rango de h. Resultan las dos cotas.

## Consecuencias

- Hasta X hay O(E(X)) terminales sin circuito a ningún techo, tomando M=X². En un [rayo](RAYO_FUENTE.md) los primeros t nodos son distintos y su máximo debe ser Ω(t^(1/α) (ln t)^(1/(2α))) al crecer t.
- Una cadena abierta tiene O(E(M)) nodos. Lo mismo vale para un circuito simple con precio máximo ≤M. Al retirar la flecha de mayor precio c quedan todos sus nodos bajo c−1 y unidos por las restantes flechas. Por inyectividad y unicidad de sucesor están fuera de los circuitos activos en ese corte. Forman parte de una sola cadena, incluso para un lazo.
- Ordenar las longitudes ℓⱼ de mayor a menor. Se cumple ℓⱼ≤Q(M,j)/j. Por tanto para 1<s≤1/α,

      Σⱼ ℓⱼ^s = Oₛ(M).

  En efecto, sumar (M/j)^(s/2)(1+ln(M/j))^(s/4) cuesta Oₛ(M) por s<2. El segundo término cuesta Oₛ(E(M)^s) por s>1. Esto permite pasar de frecuencias de longitudes fijas a la media cuando aquéllas tienen límite, dado que hay [M/24+o(M) cadenas](SUMA_PERIODOS.md).
- Bajo la [ley de mínimos](MINIMOS_ESCALA.md), K=M/X→∞ y KB(X)=o(X), se eligen r=N(X,M)∼cκ M/K² cadenas de mínimo hasta X. Su longitud media completa es O(K(1+ln K)^(1/4)+K² M^(−δ)/√ln M). Además A(X,M) tiene orden X²/M para K=O(X^δ√ln X) en ese régimen, pues A≥N. Sólo este apartado usa la constante externa c>0 de la ley de mínimos.

## Verificación y límite

[LimiteCadenas](LimiteCadenas.lean) verifica la clasificación, la coincidencia del índice temprano por componente y el paso a la cadena de un mínimo. Las estimaciones de suma, los momentos y las consecuencias son pruebas escritas. El [control](control_limite_cadenas.py) reconstruye la red y clasifica cada nodo. En M=25697 aparece el tercer caso para x=17131. En M=1048576 se cuentan 43691 cadenas con 48927 nodos, máximo 9 y suma 72 para las diez mayores. Estos cortes no determinan el crecimiento de la cadena más larga ni excluyen rayos.

La [extensión a techos variables](CORTE_CIRCUITO.md) incluye las intersecciones de todos los circuitos con [1,X].
