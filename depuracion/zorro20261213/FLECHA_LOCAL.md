# Ratón, Leonas, Cigarras y Vicuñas · Certificar la flecha por búsquedas acotadas

17 de diciembre de 2026 · C167, B158 y A157 · [Corte inverso](CORTE_INVERSO.md) · [Evidencia](evidencia_flecha_local.txt)

Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. En la activación n≥0 poner cₙ=24n+17, M=cₙ−1, dₙ=18n+13. Sean a y b los mínimos de las componentes respectivas de sₙ y dₙ bajo M.

## Decisión exacta o pendiente

Fijar dos naturales t,h, plazos directo e inverso.

1. Buscar bajo M los orígenes de primera marca n hasta profundidad h. Si quedan rastros en h, dejar pendiente. Si se agotan, obtener a como menor origen positivo ≤M. Existe porque sₙ pertenece a la componente.
2. Recorrer desde dₙ las fechas j=0,…,t. Si el valor baja de a antes de hallar evento exterior, se certifica b<a. En efecto, el recorrido limpio hasta ese valor los conecta bajo M por [ConexionMarca.conexion](ConexionMarca.lean). En la fecha t sólo se hace esta comparación.
3. Si se encuentra primero un evento exterior k en j<t, buscar bajo **el mismo M** los orígenes de primera marca k. Si quedan rastros en h dejar pendiente. Si se agotan, se obtiene b. Si se acaba el tramo directo sin decidir, dejar pendiente.

Cuando a=b hay [cierre](CIERRE_TECHO.md) y ninguna flecha. Cuando a>b se dibuja sₙ→a, completando un circuito. Cuando a<b se dibuja sₙ→b, sin completarlo. [FlechaLocal](FlechaLocal.lean) certifica la validez de las dos decisiones finitas apoyándose en el [criterio de activación](CADENA_TECHO.md). La decisión se conserva al ampliar los plazos.

## Cuántas quedan pendientes

Sean L≥1 y t≥1 enteros, h=2t, u=⌊t/20⌋ y θ=31/32. Entre las activaciones de precio cₙ≤L, la cantidad pendiente es

    O(L θ^(u/2) + 2^(h+u)).

La primera búsqueda pendiente cuesta O(L θʰ+2ʰ) por el [corte inverso](CORTE_INVERSO.md), que usa ρ=(1+√3)/(2√2)<θ. Basta analizar las demás hasta la fecha u, incluso si se permitieron más pasos.

**Evento en j<u.** Si el índice es k, entonces cₖ<Tʲ(dₙ)≤(3/2)^j(dₙ+1)≤(3/2)^u L, usando T(x)+1≤3(x+1)/2. Por cada k hay dos valores de entrada y cada uno tiene a lo sumo 2ʲ antecesores a distancia j. Los dₙ son distintos. Aunque M depende de n, una segunda búsqueda pendiente exige Fondo(h,k), que prescinde de M. Así el coste total es

    O(2^u (2ʰ+(3/2)^u L θʰ)) = O(2^(h+u) + L θ^(u/2)),

ya que h≥40u y 3θ^40<√θ.

**Ningún evento en j<u.** Si aún no se decidió por caída, Tᵘ(dₙ)≥a. Separar dos posibilidades.

- Si a≤L θᵘ y su primera marca n bajo M tiene fecha ≥u, contar por Fondo(u,n). Con fecha <u, el par formado por a y su fecha determina n, dando a lo sumo uL θᵘ casos. Ambas contribuciones juntas son O(2ᵘ+L θ^(u/2)).
- Si a>L θᵘ, suponer L≥2ᵘ o absorber todos los índices con el segundo término. Para r entradas impares en u pasos, Tᵘ(dₙ)<(3ʳ/2ᵘ)(dₙ+2ᵘ) obliga a 3ʳ/2ᵘ>θᵘ/2. Cubrir los dₙ por períodos completos de 2ᵘ orígenes consecutivos. El promedio de √(3ʳ/2ᵘ) en cada uno es ρᵘ. Por tanto hay O(L ρᵘ θ^(−u/2)) casos.

Esto demuestra la cota sin suponer que dₙ llegue a 1. Para t fijo la proporción pendiente al crecer L tiene límite superior exponencialmente pequeño en t. No se necesita que cada activación se resuelva individualmente por este procedimiento.

## Cotejo independiente

El [control](control_flecha_local.py) compara cada decisión con las uniones de [control_emparejar_fuente.py](control_emparejar_fuente.py). Para n=0,…,50000 se resuelven 49937 a t=32 y 50000 a t=64. A t=128 se resuelven las 50001 con 34184 caídas, 1986 circuitos detectados al comparar los dos mínimos y 13831 uniones con a<b. Se usó h=2t. Los totales corresponden sólo a este intervalo.
