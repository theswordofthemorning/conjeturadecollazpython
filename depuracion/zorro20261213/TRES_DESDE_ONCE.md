# Ratón, Leonas y Cigarras · Una familia que admite repetir la prueba

15 de diciembre de 2026 · [Clase 11](CONSULTAS_NUEVE.md) · [Coste](ESPERA_RAMA.md) · [Escalas](ESCALAS.md) · [Evidencia](evidencia_tres_desde_once.txt)

**Fijar cualquier D≥1. Bastaría probar que, entre los x=9k+2 hasta X, salvo O(X^0,84) excepciones, cada uno se reúne con algún Rᵈ(x), 1≤d≤D.** Cada origen elige su propia distancia. Se puede reemplazar esta condición por una con distancias crecientes si se mejora un poco la cota de excepciones. Las dos cotas superiores están abiertas.

En los enteros positivos T divide por dos los pares y lleva los impares a (3n+1)/2. Se continúa tras 1. Escribir x∼y si Tⁱ(x)=Tʲ(y) para algunos i,j≥0, g(a) para la clase de 2a−1 y H(a) para g(a)=g(2a). La distancia d de R(x)=9x+2 cuenta aplicaciones de R. Los relojes de T son libres.

## Pasar a la familia estable

Para q=12k+11, H(q) equivale a 9k+8∼R(9k+8). El problema para repetir el argumento es que R cambia la clase módulo 9. En cambio para p=12k+3 y x=9k+2,

    T³(2p−1)=x,    T⁴(4p−1)=81k+20=R(x),    R(x)≡x mod 9.

Por tanto H(p) equivale a x∼R(x). La [tabla](tres_desde_once_20261215.txt) pasa de H(q) a consultas H(p) en esta segunda progresión. Cada fila a,b,w trata q=av+b para todo v≥0. Las [cifras de w](UNA_CLASE.md#por-qué-basta-una-clase) describen el camino de q a 2q. Se usan las igualdades de Ratón y las consultas con

    p≡3 mod 12,     q/4≤p≤3072q.

Los nueve restos iniciales módulo 108 se dividen por paridad hasta dar catorce hojas de módulo a lo sumo 864. Hay 348 aristas, 48 de ellas consultas. [TresDesdeOnce](TresDesdeOnce.lean) y la tabla generada prueban en Lean la cobertura y las cotas para todo v. También certifican que H(p) en toda la segunda progresión equivale a Collatz.

**Cada p puede intervenir en tres posiciones como máximo, contando todas las filas y todos los q.** En una posición p=uv+t la pendiente u es positiva. Sólo hay que contar las congruencias p≡t módulo u, aun permitiendo v negativo. En k=(p−3)/12 el periodo común de las 48 congruencias es 35 831 808. [El verificador](tres_desde_once.py) recorre el periodo y coteja el máximo separando las potencias de dos y de tres con [el control de las dos hijas](dos_hijas.py). El primer p de carga modular tres es 3339. El recuento de multiplicidad es un cálculo finito externo a Lean.

Sea A(N) el número de q≤N de la clase 11 que fallan H y F(X) el de x≤X de la clase 2 módulo 9 que nunca se reúnen con R(x). Como x=(3p−1)/4, asignar a cada q fallido una consulta que falla da

    A(N) ≤ 3 F(2304N).

Para [una banda](VENTANA_ESCALAS.md) Y≤q≤18 874 368Y sólo entran x entre (3Y−4)/16 y 2304·18 874 368Y. La restricción inferior sigue siendo útil para grupos separados de bandas.

## Pasar del primer salto a varios

Sea U_D(X) el número de x≤X, x≡2 módulo 9, sin reunión con ninguno de R(x),…,Rᴰ(x). Fijar m entero positivo, M=2ᵐ y

    pₘ=99√2/√m + 2200/m,     Z=9ᴹ(2304N+1).

**Si (D−1)pₘ<1, entonces A(N)≤3M U_D(Z).** Para cada x contado por F(2304N) mirar los M sitios z=Rⁱ(x), 0≤i<M. Todos son de la clase estable. Entre ellos a lo sumo Mpₘ quedan sin certificado del salto uno en m+1 pasos, por la [cuenta de una rama](ESPERA_RAMA.md#permitir-distancias-que-crecen). Si todos tuvieran algún salto de longitud hasta D, elegir el primero cuando se pueda. El coste sería a lo sumo (D−1)Mpₘ<M y la regla de coste uniría x con R(x). Los saltos que rebasan el bloque están permitidos.

Luego alguno de esos z falla los D saltos. Se tiene 4z+1=9ⁱ(4x+1), así que z≤Z y, dado i, se recupera x. Cada z recibe a lo sumo M cargas. [EstableSaltos](EstableSaltos.lean) certifica la estabilidad, la composición, la recuperación y la regla finita de coste.

Para D fijo se puede fijar m suficientemente grande una sola vez. La cota U_D(X)=O(X^0,84) implica entonces A(N)=O(N^0,84) y [cierra la copa](ESCALAS.md#la-obstrucción-en-el-exponente-084). En sentido inverso Collatz haría U_D idénticamente cero. La constante 9ᴹ puede ser enorme.

## Una distancia que crece con cada origen

Para z≥2 definir D(z)=max(1,⌊√(log₂ log₂ z)/200⌋). Sea U(X) la cuenta anterior usando para cada sitio su D(z). Para todo ε>0 fijo basta probar

    U(X)=O(X^0,84 · 2^(−ε√(log₂ X))).

En particular sirve cualquier exponente fijo menor que 0,84. Tomar m=⌊(99/200)log₂ log₂ N⌋ para N grande. Entonces M≤(log₂ N)^0,495, Z=N·2^O((log₂ N)^0,495) y

    D(Z)pₘ → 99√2/(200√0,495) < 1.

Todo sitio z≤Z que cumple su propia condición tiene un salto de longitud a lo sumo D(Z). Por ello A(N)≤3M U(Z). El ahorro con √(log₂ Z) absorbe log₂ M y el incremento 0,84·log₂(Z/N). Vale de nuevo el criterio de escalas. Este cálculo no justifica quitar el ahorro en el caso variable.

## Qué sigue faltando

La familia estable incluye el borde x=2. El paso de una a varias distancias cambia la pregunta de reunión en toda la familia. No da un aumento medido de la cobertura de los 6800 padres. Tampoco elimina la [barrera de los plazos](SALTOS_SIMULTANEOS.md#incluso-con-tiempo-adicional). La prueba allí vale igualmente para x=9k+2 con 2ʰ≤k<2^(h+1), pues recorre los mismos restos y x≥2ʰ. Aun ofreciendo todas las distancias, h+⌊79h/1000⌋ pasos dejan al menos c·2^(0,841h) pendientes. Hace falta otro certificado o más tiempo de T.

Las implicaciones asintóticas son escritas y dependen de las cotas externas citadas en Escalas y en la regla de coste. Para reproducir, compilar antes [TablaOnce](BANDA_ONCE.md#comprobación) y [EsperaRama](ESPERA_RAMA.md), con el directorio temporal en LEAN_PATH.

    lean -o "$directorio/TresDesdeOnce.olean" TresDesdeOnce.lean
    python3 -B tres_desde_once.py --ruta . --destino "$directorio/TablaTres.lean" --buscar
    (cd "$directorio" && lean -o TablaTres.olean TablaTres.lean)
    lean EstableSaltos.lean

La [tabla de visitantes](TABLAS_CONOS.md) y [el umbral mejorado](UMBRAL_CONOS.md) permiten ahora exponente 0,91, una pérdida subpolinómica y divisor 141 en el tope variable.
