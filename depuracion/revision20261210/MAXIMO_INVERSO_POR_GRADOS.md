# Vicuñas. Una sola fecha posible para cada nuevo máximo inverso

Al añadir el trit número r al residuo del blanco, el máximo inverso puede actualizarse comprobando **un solo reloj**. En los primeros s grados se necesitan O((s+1)²) pruebas de aditivo empleando únicamente el [límite elemental](MAXIMO_INVERSO_POR_RESIDUO.md). Si se filtran también los prefijos directos, bastan O((s+1)^(1+δ)/(log(s+2))^(3/2)) pruebas, donde δ=H₂(log₃2)<1 y H₂ es la entropía binaria en bits. La misma cota recupera todas las palabras de ganancia ≥αMₛ para 0<α≤1 fijo. Se trata del número de candidatos enteros que se comprueban. Cada comprobación trabaja con enteros de O(s+1) bits para α fijo y tiene coste polinómico.

## Actualizar el máximo con un trit

Sea m=Mᵣ₋₁≥1. Para un nuevo máximo al grado r, la última operación inversa debe tomar un padre impar. De haber acabado en duplicación, el prefijo tendría el doble de ganancia y el mismo peso, de modo que ése sería un candidato mejor. El tramo desde el último peso r−1 consiste en e−1 duplicaciones y un padre impar, con ganancia 3/2ᵉ≤3/2. Por tanto cualquier nuevo máximo G está en (m,3m/2]. A peso r las ganancias 3ʳ/2ʰ distan un factor dos al cambiar h en uno. Si existe tal reloj es h=⌊log₂(3ʳ/m)⌋ y debe satisfacer h≥r y G≤3m/2. No hay empate con un máximo de peso previo por unicidad de la factorización. En ese reloj, todo prefijo inverso de una maximizadora tiene ganancia ≤G, y se comprueban sus posibles aditivos. Basta que se acepte uno para que Mᵣ=G. Si se conservan todos los aceptados se obtienen todos los empates. Si el reloj falla se conserva Mᵣ₋₁. El residuo módulo 3ʳ basta para esta decisión.

Para una lista a fracción α del máximo final sólo se exploran las ganancias del intervalo cerrado [αMₛ,Mₛ]. Hay O(1+log(1/α)) relojes por peso. Esto reduce también la segunda pasada. La palabra vacía inicia el cálculo y los relojes pares puros se incluyen cuando corresponde.

## El filtro binario y su tamaño

Si w=u·v es una palabra directa de ganancia ≥αMₛ, su sufijo v es un prefijo inverso legal en el mismo blanco. Como G(v)≤Mₛ y G(w)=G(u)G(v), **cada prefijo directo tiene ganancia ≥α**. En particular, antes del impar de índice i contado desde cero, su posición pᵢ cumple 2^pᵢ≤3ⁱ/α. Junto con pᵢ≥i, esto acota el aditivo entre 3ʳ−2ʳ y

    Uᵣ = Σ_{0≤i<r} 3^(r−1−i) 2^⌊log₂(3ⁱ/α)⌋.

U₀=0. La suma tiene una recurrencia de un paso y Uᵣ≤r·3ʳ/(3α). Los candidatos son B=B₀+k·3ʳ en ese intervalo, con B₀=2ʰx mod 3ʳ. Sus primeros l bits de paridad son los del entero n≡−B/3ʳ módulo 2ˡ, para l≤h. Cuando k aumenta en uno, n disminuye en uno. Se elige l como el menor entero con 2ˡ al menos igual al número máximo de candidatos k, limitado además por r. Para α fijo y r grande, l=log₂r+Oα(1), pues cada sumando de Uᵣ está entre 3^(r−1)/(2α) y 3^(r−1)/α. La longitud del intervalo de k queda así cubierta por un periodo binario; los pocos grados iniciales se atienden directamente si hacen falta varios periodos.

Se tabulan los restos de n cuyas primeras l paridades mantienen todos los prefijos a ganancia ≥α. Para cada resto de la tabla se recupera k por una sustracción módulo 2ˡ. Así se enumeran directamente los supervivientes, sin recorrer una lista lineal para descartarlos. Bajo bits justos, la probabilidad de no descender de uno hasta l es O(ρˡ/(l+1)^(3/2)), con ρ=2^(δ−1). Puede usarse el conteo de palabras sin descenso de Weaver. Para barrera α fija se antepone una cantidad fija de salidas impares que suban la ganancia a 1/α o más; se obtiene la misma cota con constante dependiente de α. Los restos módulo 2ˡ y las palabras de l paridades están en biyección. El número en la tabla es, por ello, Oα((r+1)^δ/(log(r+2))^(3/2)). Sumando en r se obtiene la cota anunciada. Las tablas para todas las longitudes necesarias se pueden construir en Oα(s log(s+2)) pasos de paridad. [Weaver 178, §2](https://rstation.ai/problems/collatz/papers/178/v1) y [cotejo de la tasa](DESCENSO_Y_PRIMER_MENOR.md).

Para un máximo de peso r el reloj está fijado, y por tanto la **multiplicidad** está igualmente acotada por O((r+1)^δ/(log(r+2))^(3/2)), uniformemente en el residuo. Este resultado limita las palabras empatadas incluso en un blanco elegido adversamente.

## Verificación

A grado 151, en la raíz de la [rampa de 150](SALTO_DE_UNO_A_ONCE.md), se necesitan 253 pruebas de aditivo para recuperar el máximo 27/8 con su palabra. El método inicial de dos pasadas hacía 445668. Para la lista completa a 1/16 del máximo, las dos implementaciones recuperan las mismas 63 palabras, con 136076 y 4008307 pruebas respectivamente. La versión por grados decodifica de nueve en nueve las paridades forzadas por B y termina por pasos individuales. Se cotejaron todas las listas en todos los residuos de grados 0 a 7 para α=1, 1/2 y 1/5. [Código](cotejar_prefijos_del_maximo.py) y [salidas](evidencia_prefijos_del_maximo.txt).

[Lean](VicunasMaximoPorGrados.lean) comprueba la multiplicatividad en una concatenación, la supervivencia de todo prefijo, el factor máximo de un nuevo tramo impar y la imposibilidad de dos fechas en la banda. El conteo asintótico y el algoritmo completo tienen prueba escrita.
