# Ratón, Leonas, Cigarras y Vicuñas · Ley límite de las longitudes

17 de diciembre de 2026 · C170, B161 y A160 · [Componente local](COMPONENTE_LOCAL.md) · [Concentración](CORTE_CIRCUITO.md) · [Evidencia](evidencia_ley_longitud.txt)

En la red P,D,R,V hasta M, contar nodos del emparejamiento de fuentes con mínimos perdidos. Sea Aⱼ(M) la cantidad de cadenas abiertas de j nodos y Bⱼ(M) la cantidad de circuitos activos de j nodos, j≥1. Incluir cadenas aisladas y lazos. Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1.

**Existen sucesiones computables aⱼ,bⱼ≥0 y una constante γ>0 tales que**

    Σ_{j≥1} j (|Aⱼ(M)/M−aⱼ| + |Bⱼ(M)/M−bⱼ|) = O(M^(−γ)).

Además

    Σ aⱼ = 1/24,     σ = Σ bⱼ > 0,     Σ j(aⱼ+bⱼ) = 1/12.

Por tanto para una cadena abierta uniforme la ley límite es 24aⱼ y para un circuito activo uniforme es bⱼ/σ. Convergen también las medias de nodos, respectivamente 24Σ j aⱼ y (Σ j bⱼ)/σ. Elegir un terminal uniforme da a los dos tipos y tamaños las probabilidades límite 12j aⱼ y 12j bⱼ. Ninguna de estas afirmaciones requiere la ley de mínimos pequeños.

## Truncar conservando tamaños exactos

Fijar un entero t≥1, h=40t, θ=31/32. Se omiten por completo los objetos que aún no se certifican.

**Cadenas.** Omitir las componentes de exceso, O(M^β/(ln M)^(5/2)) por la [suma de períodos](SUMA_PERIODOS.md), β=H₂(log₃ 2). Cada otra cadena abierta tiene un único índice exterior n, con sₙ≤M<cₙ=24n+17. Enumerar los n con M<cₙ≤2ᵗM. Para cada uno ejecutar el [árbol inverso](CORTE_INVERSO.md) bajo M hasta h. Si se agota y la lista hasta M es no vacía, contar la cadena de la [componente reconstruida](COMPONENTE_LOCAL.md). El número de árboles sin agotar es O(2ʰ+2ᵗM θʰ).

Para los n excluidos por cₙ>2ᵗM, escribir sₙ+1=2ʳv con v impar. Se tiene cₙ+1=(3/2)^(r−1)(sₙ+1), pues 3ʳv=36n+27. Si r≤t se obtendría cₙ+1≤(3/2)^(t−1)(M+1)≤2ᵗM. Por tanto 2ᵗ divide sₙ+1, y se pierden O(M/2ᵗ) cadenas por la unicidad de las fuentes.

**Circuitos.** Para cada cₙ≤M aplicar la [decisión de flecha](FLECHA_LOCAL.md) con plazo directo 20t e inverso h. Si completa circuito, el primer árbol ya agotado proporciona su cadena entera bajo cₙ−1. Se cuenta su tamaño una vez, al precio máximo. Hay O(M θ^(t/2)+2^(41t)) decisiones pendientes.

Escribir U(M) para el par de histogramas dividido por M, Uₜ(M) para lo conservado con igual divisor. Usar de momento la norma suma sin peso entre ambas columnas y todos los tamaños. Por 2θ^40<√θ,

    ‖U(M)−Uₜ(M)‖₁ = O(θ^(t/2) + 2^(41t)/M + M^(β−1)).

## Una sola partición para todos los tamaños

Se demuestra que existe un vector racional finito uₜ y una constante absoluta C>1 con

    ‖Uₜ(M)−uₜ‖₁ ≤ Cᵗ/M.

La clave es acotar la variedad de expresiones que se comparan, incluso si el algoritmo realiza muchas comparaciones. Para ambos histogramas se puede recorrer 0≤n≤2ᵗM y decidir la contribución de un índice. A continuación se detallan todos los tipos de operaciones necesarios.

1. Las dos entradas 36n+26 y 108n+80, el precio y dₙ=18n+13 son afines enteros. En la rama directa de los circuitos se aplican hasta 20t pasos de T y se lee el índice de una entrada por división entre 36 o 108 tras restar 26 u 80. En cualquier árbol se parte de esas dos formas de entrada para el índice encontrado y se aplican a lo sumo 40t pasos y→2y o y→(2y−1)/3. Se decide por congruencias y comparaciones qué ramas son válidas.
2. Los itinerarios completos están en el propio árbol. Para cada vértice enumerado se leen los índices registrados y se detectan las fuentes usando r<h y 3ʳ(x+1)/2ʳ. Los precios internos y sus índices, las etiquetas bajo cada techo inferior, los mínimos de las ramas y las flechas se obtienen por comparación o selección de estos valores. Las conexiones a todos los techos se resuelven en la misma lista. Para calcular la longitud se siguen índices de la lista ya elegida. Este último recorrido no compone nuevas funciones afines en cada flecha.
3. Por tanto los valores aritméticos dependientes de n, antes de comparar, son de la forma (A n+B)/D con A,B enteros, D un producto de potencias de 2 y 3 y |A|,|B|,D≤C₁ᵗ para una constante absoluta. En efecto, una sucesión de O(t) multiplicaciones, adiciones y divisiones por constantes acotadas de los tipos anteriores eleva la altura a lo sumo por un factor fijo por paso. La lectura de r usa congruencias módulo potencias de 2 de exponente ≤h. Los otros módulos son fijos. El parámetro M sólo interviene en comparaciones, incluido el límite 2ᵗM. Así hay a lo sumo C₂ᵗ expresiones y comparaciones diferentes, con independencia del número de ramas que se examinen. Basta contar las tuplas de coeficientes posibles.

Fijar una clase de n módulo P=6^(c t) para un entero absoluto c suficientemente grande. Este P es múltiplo de todos los denominadores multiplicados por los módulos consultados. En esa clase cada test de divisibilidad o residuo, allí donde se invoque, tiene resultado fijo. Las comparaciones restantes toman el signo de

    a n − b M + d,

con coeficientes enteros de magnitud a lo sumo C₃ᵗ. Si a=b=0 se usa d, incluso cuando es cero. Si a=0 y b≠0 el signo se estabiliza para M>C₃ᵗ. Para a≠0 se corta el intervalo real 0≤z≤2ᵗ de z=n/M en las raíces racionales de az−b. Salvo O(1+|d|) índices enteros por comparación se puede usar el signo de az−b sin término constante, descartando también los puntos de corte. Esto se debe a que el fallo exige |an−bM|≤|d|.

En cada intervalo abierto y clase de residuos la salida queda fija, incluyendo su tamaño o la decisión de omitirla. El recuento de índices por intervalo y residuo satisface

    cantidad = M·longitud/P + O(1).

Asignar el peso racional longitud/P a la salida de cada celda. Los puntos aislados no dan peso. Resulta uₜ. Tanto el número de celdas como el de índices descartados en todas las comparaciones son a lo sumo exponenciales en t. Un índice contribuye a lo sumo una unidad por histograma, así que sumar los errores absolutos por todos los tamaños sólo cuesta O(C₄ᵗ) antes de dividir por M. Para M≤C₃ᵗ basta la cota trivial de 2·(2ᵗM+1) y aumentar la base. [CeldasLongitud](CeldasLongitud.lean) comprueba las desigualdades enteras de prefijo, intervalo, banda de borde y conservación del residuo.

## Pasar al límite y recuperar las medias

Al comparar dos plazos fijos y hacer crecer M, resulta ‖uₜ−uᵥ‖₁=O(θ^(t/2)+θ^(v/2)). Por completitud hay un límite U=(a,b) con ‖uₜ−U‖₁=O(θ^(t/2)). Elegir ahora t=⌊ε ln M⌋ con ε>0 suficientemente pequeño da ‖U(M)−U‖₁=O(M^(−γ₀)) para algún γ₀>0. Basta ε ln máx(C,2^41)<1.

Tomar s=2/(1+β)>1. Las sumas de potencias para [cadenas](LIMITE_CADENAS.md) y [circuitos](CORTE_CIRCUITO.md) dan Σ j^s (Aⱼ(M)+Bⱼ(M))/M=O(1). El mismo límite superior sirve para U pasando al límite primero en sumas finitas. Por Hölder sobre los valores absolutos de las diferencias, la norma con peso j es O(M^(−γ₀(1−1/s))). Esto prueba el enunciado con un exponente positivo, sin pretender un valor óptimo.

Hay M/24+o(M) cadenas abiertas y M/12+o(M) terminales por el [recuento de componentes](SUMA_PERIODOS.md). Los nodos de las cadenas y los circuitos forman una partición de esos terminales. Se obtienen las dos igualdades anunciadas. Para σ>0 tomar X=⌊εM⌋ con ε fijo pequeño. De X/12+o(X) terminales hasta X, a lo sumo O(ε²M)+o(M) están fuera de circuito activo por [densidad](LIMITE_CADENAS.md). Fijando ε suficientemente pequeño quedan Ω(M) nodos en circuitos. Así Σ j bⱼ>0 y σ>0.

La construcción permite encerrar las constantes aunque no se conozcan los factores implícitos de las cotas. Cada uₜ ≤ U coordenada a coordenada por omitir únicamente resultados sin certificar. El residuo racional

    1/12 − Σ j ((uₜ)ₐ,ⱼ + (uₜ)ᵦ,ⱼ)

es exactamente el error total con peso j y tiende a cero por convergencia coordenada y dominación por U. Enumerar las celdas hasta que el residuo sea menor que la tolerancia da un algoritmo finito. El coste de esta enumeración puede ser muy elevado.

## Medición independiente y límites

El [control](control_ley_longitud.py) actualiza mínimos y longitudes por unión de cadenas sin construir los árboles. Hasta 262144 contrasta los histogramas con flechas explícitas. En M=16777216 se obtienen 699051 cadenas con 782701 nodos y 505822 circuitos con 615400 nodos. Las medias observadas son 782701/699051 y 307700/252911. La última columna numérica previa al histograma es la distancia con peso j respecto al corte anterior, multiplicada por mil millones y truncada, usando el vector cero al inicio.

Los números en esos cortes no encierran por sí solos las medias límite. La prueba de convergencia, la estimación de complejidad y el procedimiento de aproximación son escritos. Lean cubre los pasos finitos citados, incluida la recuperación de conexiones, sin formalizar la ley completa.
