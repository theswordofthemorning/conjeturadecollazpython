# Ratón, Leonas, Cigarras y Vicuñas · Llegadas a un conjunto de valores altos

17 de diciembre de 2026 · C164, B155 y A154 · [Fechas de cruce](RELOJ_ADITIVO.md) · [Evidencia](evidencia_peso_llegada.txt)

Sea T en los positivos, con T(x)=x/2 para pares y (3x+1)/2 para impares, prolongado tras 1. Fijar N=2ʰ, K≥1 y un conjunto arbitrario de R≥1 enteros y≥KN. Escribir log⁺ z=máx(0,ln z) para z>0.

**El número de pares (x,i) con N≤x<2N, 0≤i≤h y Tⁱ(x) en el conjunto está acotado, con constante absoluta, por**

    O(mín(N/K, √(NR/K) · (1+ln K+log⁺(N/(KR)))^(1/4))).

La misma estimación se aplica cuando algunos objetivos no son alcanzables o se usa una cota superior R para su cantidad. No se exige equidistribución de los objetivos.

## Un solo peso por valor y fecha

Con rᵢ el número de entradas impares anteriores a i y Vᵢ la [corrección aditiva](CRUCE_ADITIVO.md), se tiene 2ⁱTⁱ(x)=3^rᵢ(x+Vᵢ). Aquí N≤x+Vᵢ<3N por Vᵢ<2ⁱ≤N. Resulta

    3^rᵢ N ≤ 2ⁱy < 3^(rᵢ+1) N.

Luego rᵢ es único para y,i fijos. Si Vᵢ<2t y t es entero positivo, hay a lo sumo 2t orígenes por valor y fecha, por el intervalo (2ⁱy/3^rᵢ−2t,2ⁱy/3^rᵢ]. [PesoLlegada](PesoLlegada.lean) formaliza ambas afirmaciones.

## Sumar las fechas

Para una familia finita de cantidades fᵢ≥0 con fᵢ≤D, poner W=Σ fᵢ y H₂=Σ(i−c)² fᵢ alrededor de cualquier centro entero c≥0. Entonces

    W³ ≤ 64 D² (W+H₂).

Si W≤4D resulta de inmediato. Si W>4D, las fechas a distancia ≤W/(4D) del centro suman a lo sumo W/2+D≤3W/4. La masa restante da H₂≥W³/(64D²). [MomentoFechas.cubo](MomentoFechas.lean) verifica la desigualdad entera. Para un centro real basta redondear al entero más cercano y recortar en cero, lo que sólo cambia una constante al incluir W.

Partir Vᵢ en [0,2) con t=1 y [t,2t) para t=2,4,8,… . En cada grupo tomar por fᵢ la cantidad de llegadas en la fecha i. Se tiene D=2Rt. Toda llegada exige Sᵢ=ln(3^rᵢ/2ⁱ)≥a=ln(K/3). Tomar b=ln t. En t=1 se usa la variante sin límite inferior de corrección. Como la octava realiza todas las palabras, el [momento centrado de los cruces](RELOJ_ADITIVO.md) da, con centro b/ν+(a+b)/μ,

    W = O(N/(Kt)),     W+H₂ = O((N/(Kt))(1+ln K+ln t)).

Así queda para cada t la menor de esas dos cotas de masa,

    O(N/(Kt)),     O((Rt)^(2/3) · ((N/(Kt))(1+ln K+ln t))^(1/3)).

## Equilibrio

Escribir U=N/K, B=1+ln K+log⁺(U/R), t₀=√(U/R) B^(−1/4). La primera cota sumada en todos los t da O(U). Si t₀<1 esto es suficiente porque U<√(UR) B^(1/4). En otro caso, hasta t₀ usar la segunda con 1+ln K+ln t≤B. Es una suma geométrica de razón 2^(1/3) y da O(√(UR) B^(1/4)). Por encima de t₀ la primera da O(U/t₀), del mismo orden.

El [control](control_peso_llegada.py) recorre octavas completas y agrupa por fecha y valor. En h=16 las 1114112 llegadas dan 646219 grupos con peso único. Se cotejan además 17731 listas de fechas para entradas de evento exterior bajo N, agrupadas por valor y banda de corrección. La cota asintótica depende del argumento escrito de ocupación.
