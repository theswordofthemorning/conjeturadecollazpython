# Ratón, Leonas, Cigarras y Vicuñas · Densidad de los circuitos de terminales

17 de diciembre de 2026 · C206, B197 y A196 · [Récords](RECORD_FUENTE.md) · [Cruce conjunto](CRUCE_ADITIVO.md) · [Evidencia](evidencia_densidad_circuitos.txt)

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Tomar los terminales x>1 de la red P,D,R,V. Son los x congruentes con 3 o 7 módulo 12 tales que, al escribir x+1=2ʳv con v impar, se tiene 3ʳv≡3 módulo 4. En el [emparejamiento](EMPAREJAR_FUENTE.md), cada fuente sₙ apunta al mínimo que desaparece a precio cₙ=24n+17, si lo hay. Sea A(X,M) la cantidad de terminales 1<x≤X sin circuito de esas flechas con todos sus precios ≤M. Admitir lazos.

Poner p=log₃ 2, β=H₂(p), α=(1+β)/2≈0,9749777636 y δ=1−α. Para enteros M≥X≥2 se tiene, **uniformemente en M**,

    A(X,M) = O(X²/M + X^α/(log X)^(1/4)).

En particular para M/X→∞ se cubre una proporción que tiende a uno entre los terminales, cuya [densidad natural](LEY_UNITARIA.md) es 1/12. Los que no pertenecen a ningún circuito, aun sin techo, son O(X^α/(log X)^(1/4)) hasta X, tomando por ejemplo M=X². Un circuito aquí es una vuelta por el emparejamiento. Un nodo de un circuito podría pertenecer a una clase de encuentro ajena a 1. La [equivalencia con Collatz](EMPAREJAR_FUENTE.md) requiere cobertura universal.

## Contar a la vez todas las marcas de orígenes pequeños

Para Y<2^W tomar la unión U de los valores que visitan los orígenes 1,…,Y hasta justo antes de su primera salida de [1,2^W). Si no salen, conservar todos los valores distintos. Con 3^q≤2^W,

    |U| ≤ D(W,q) + Y·(3W²+W(W+1)).

Agregar los orígenes de uno en uno. Detener cada tramo en la primera salida, repetición propia o entrada en la unión anterior. La unión queda cerrada bajo los pasos de T que se mantienen en el intervalo. Así se obtienen tramos disjuntos, a lo sumo Y. En cada uno, [TramosDisjuntos.tramo](TramosDisjuntos.lean) acota la longitud por la suma de los cargos individuales más el término de borde. Cada valor contribuye una sola vez a los cargos. Su suma global está acotada por el [bosque de prefijos](LONGITUD_PREFIJOS.md) D(W,q). [UnirTramos](UnirTramos.lean) y [UnionOrbitas](UnionOrbitas.lean) formalizan la construcción de una lista inyectiva que contiene U y satisface la cota.

Supóngase 9(L+1)≤2·2^W. Contar los índices n con cₙ≤L que son primer evento exterior bajo cₙ−1 desde algún 1≤m≤mín(Y,cₙ). El techo puede variar con n. Hasta la fecha i de ese evento inclusive, todos los eventos tienen precio ≤cₙ. El valor Tⁱ(m) es par, igual a 36n+26 o 108n+80. Los pares anteriores y éste cumplen 2(Tʲ(m)+1)≤9(cₙ+1) por [PicoOrdinario.parHasta](PicoOrdinario.lean). Cada impar anterior crece hasta un par dentro del mismo tramo. Así Tⁱ(m)∈U. El valor determina n por T^(i+2)(m)=27n+20. Esto acota el número de índices por la misma suma anterior, como prueba [BosqueEventos.cantidad](BosqueEventos.lean).

## Tres casos en una octava

Tomar N=2ʰ con h≥1 y considerar N≤x<2N, x≤X. Usar las 2ʰ palabras de paridad de la octava completa para las cotas superiores aunque la última octava esté truncada. Escribir Tⁱ(x)=gᵢ(x+Vᵢ) con gᵢ=3^rᵢ/2ⁱ, rᵢ el número de impares entre las primeras i entradas y 0≤Vᵢ<2ⁱ. Tomar Y=⌊N^(189/200)⌋.

1. Si Tʰ(x)>Y, entonces 3·3^rₕ>N^(189/200). Hay O(N^η) posibilidades, donde η=H₂(189p/200)<α. En efecto rₕ≥(189p/200)h−1 y 189p/200>1/2. Al pesar los bits independientes con esa probabilidad de uno, cada palabra admisible tiene peso al menos una constante por 2^(−ηh). Por comparación de potencias enteras se obtiene 0,94990<β<0,95 y η<0,974, como detalla el control.
2. Si algún evento en fecha i<h tiene precio >M, su entrada Tⁱ(x) supera M, de modo que gᵢ>M/(3N). El [cruce conjunto](CRUCE_ADITIVO.md) con t=0 da O(N²/M) orígenes.
3. Para los restantes sin circuito activo, Tʰ(x)≤Y<x. El [testigo del máximo](RECORD_FUENTE.md) da un precio máximo x<cₙ≤M alcanzado en i<h. El mismo n se detecta como primer evento exterior bajo cₙ−1 desde algún m≤Y.

## Multiplicidad en el tercer caso

Agrupar por KN<cₙ≤2KN para K=2ʲ con j≥0. Elegir L=2KN, W=h+j+4 y q=⌊pW⌋. Por la unión anterior y D(W,q)=O(2^(βW)/W^(3/2)), hay a lo sumo

    O((KN)^β / h^(3/2))

índices distintos. En efecto Y·O(W²) se absorbe uniformemente porque Y≤2^((189/200)W) y 189/200<β.

Fijar un entero t≥1. La entrada y=Tⁱ(x) del evento satisface 3KN/2≤y≤13KN. Como N≤x+Vᵢ<3N, se tiene K/2≤gᵢ≤13K. Para cada i sólo caben tres pesos rᵢ, pues el cociente de extremos 26 es menor que 3³. Para n fijo sólo hay dos entradas y. Para i,rᵢ,y fijos y Vᵢ<t, los enteros x están en el intervalo (y/gᵢ−t,y/gᵢ], a lo sumo t valores. [FibraEvento](FibraEvento.lean) verifica estas restricciones.

Al sumar las h fechas el caso Vᵢ<t cuesta O((KN)^β t/√h). En cambio Vᵢ≥t con gᵢ≥K/2 cuesta O(N/(Kt)) por el cruce conjunto, que ya incluye todas las fechas. Equilibrar con

    t₀ = N^δ h^(1/4) K^(−α).

Si t₀≥1 tomar t=⌈t₀⌉. Ambas cotas son O(N^α h^(−1/4) K^(−δ)). Si t₀<1 contar toda la franja por O(N/K) usando el cruce con umbral aditivo cero. El cociente de N/K por la cota deseada es t₀. La suma en K es geométrica porque δ>0. Finalmente sumar en N. El término N^η se absorbe por η<α y la suma de 2^(αh)h^(−1/4) está acotada por un múltiplo del último término. Esto prueba la fórmula.

## Consecuencias y alcance

Los terminales globalmente fuera de circuito tienen suma de x^(−s) finita para cada s>α, por suma en octavas. Si existiera un [rayo simple](RAYO_FUENTE.md), sus primeros k nodos quedarían todos fuera de circuito. Su máximo R satisface k=O(R^α/(log R)^(1/4)). Como R≥k, resulta R=Ω(k^(1/α)(log k)^(1/(4α))).

La estimación asintótica, la partición y estas consecuencias son pruebas escritas. Lean cubre las desigualdades finitas enlazadas. El [control](control_densidad_circuitos.py) verifica los intervalos de entropía elevando a potencias enteras, clasifica octavas y comprueba la unión en las franjas utilizadas. En los cortes completos ensayados el tercer caso quedó vacío. En el corte parcial h=14, M=25697, entra x=17131 con T¹⁴(x)=2287 y evento máximo n=1070 en fecha 2. Al pasar de M=25696 a 25697 cambia del segundo al tercer caso. La [evidencia](evidencia_densidad_circuitos.txt) incluye los dos vecinos del corte.

La [comparación con los mínimos](ENSAYOS_RECORD.md) da el orden exacto de A(X,M) en un intervalo de techos crecientes y una separación estricta de los dos recuentos.

La [cota de longitud de cadenas elegidas](LIMITE_CADENAS.md) mejora el divisor del error a √ln X.
