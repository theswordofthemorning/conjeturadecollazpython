# Ratón, Leonas, Cigarras y Vicuñas · Mínimos bajo un techo creciente

17 de diciembre de 2026 · C133, B124 y A123 · [Detector](DETECTOR_TECHO.md) · [Demora](DEMORA_DIADICA.md) · [Evidencia](evidencia_minimos_escala.txt)

En los positivos usar T(x)=x/2 si x es par y (3x+1)/2 si es impar, prolongado tras 1. Para enteros 1≤X≤M contar en N(X,M) los 1<m≤X desde los que **ningún camino** a un menor por las cuatro bajadas y sus inversas permanece bajo M. Son los mínimos mayores que 1 de las componentes bajo M que tocan [1,X].

Poner K=M/X, h=⌊log₂ X⌋, β=H₂(log₃ 2) y B(X)=X^β/(log X)^(3/2). En el régimen

    X→∞,    K→∞,    K B(X)=o(X)

se obtiene el equivalente

    N(X,M) ∼ c κ X²/M.

La misma fórmula cuenta los que además bajan estrictamente en T en las primeras h fechas. Se admite, por ejemplo, M=⌊X^(1+λ)⌋ para 0<λ≤1−β. La [constante c de las antepasadas](../revision20261210/COLA_EXACTA_GANANCIA.md) es positiva y menor que 0,690. El [factor κ de primera marca](FACTOR_MARCAS.md) está entre 0,048361940404752 y 0,048361940404760. Este régimen no incluye λ=3/25, donde se dispone de la [cota inferior por ascensos](EXCURSION_MARCAS.md).

La prueba asintótica es escrita y usa la ley ternaria citada. La separación y la precedencia de marcas se han formalizado en Lean.

## Una sola marca por mínimo

Sea z=27u+20. La condición 24u+17>M equivale a 8z>9M+7. El [detector](DETECTOR_TECHO.md) encuentra la primera visita a uno de esos z desde la fecha dos inclusive. Un índice detectado por algún x≤X identifica un único mínimo m≤X. El primer evento se registra dos pasos antes de la visita.

Si m baja en la fecha i, hay un primer evento anterior. En efecto, sin evento en las fechas menores que i, la órbita desde Tⁱ(m) conserva la detección de m, incluida la ausencia de toda marca. Al estar Tⁱ(m) bajo M y encontrarse ambas órbitas, serían conexas. Esto contradice la minimalidad. Para M≥2X, incluso la visita a z ocurre estrictamente antes de i. El valor en el evento es 36u+26 o 108u+80, su sucesor supera X y z supera M. [AntesDelEvento](AntesDelEvento.lean) prueba estos pasos y la unicidad.

Por [la cota de pendientes](DEMORA_DIADICA.md), a lo sumo O(B(X)) mínimos carecen de caída hasta h. Por tanto basta contar índices z distintos que son primera marca de algún x≤X a fecha j≤h. Todo índice contado produce un mínimo. A la inversa se incluyen todos los mínimos que ya bajaron. La diferencia es o(X/K) por hipótesis. Esto no presupone la ausencia de ciclos ni de divergencia.

## Dos leyes para contar palabras

En orden inverso desde z, un bit 0 toma el padre 2z y un bit 1 toma (2z−1)/3 cuando es entero. Se repite la regla en el nuevo valor. Si w tiene j bits y r unos, la ganancia g=3^r/2^j multiplica al antepasado al volver hacia z. Los prefijos en orden inverso tienen ganancias gᵢ. Cada w es legal en un solo cilindro módulo 3^r. Bajo Haar ternaria, que da igual masa a los residuos de cada nivel, la masa de ese cilindro es 3^(−r) y el cambio al antepasado deja Haar uniforme.

Usar también una ley auxiliar P* de bits independientes con probabilidad 3/4 de uno. La probabilidad de w es g²·3^(−r), o equivalentemente g·2^(−j). Esta última expresión permite leer los bits en sentido directo con la ley uniforme de paridades. Los cambios de ley se aplican a palabras, sin hipótesis aleatoria sobre una órbita fija.

Para una raíz y de Haar ternaria escribir G(y) para el supremo de ganancias legales, incluida la identidad. Se usa el resultado del laboratorio

    π(G>D) ∼ c/D².

La [demostración por renovación](../revision20261210/COLA_EXACTA_GANANCIA.md) usa para c>0 la cota inferior de [Weaver, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1), apoyada en la [estimación de capas del mismo autor](https://rstation.ai/problems/collatz/papers/146/v1). π es probabilidad Haar. La distribución de G difiere de la densidad de Syracuse.

## Por qué bastan L=⌊3h/8⌋ pasos

Para j≤h, todo x≤X con Tʲ(x)=z exterior satisface g>z/(X+2ʲ)>K/2 por la cota de fin de palabra. Para j>L la cantidad de esos orígenes está acotada por

    2^(h+1) E* [1_{gⱼ>K/2}/gⱼ].

Se amplía a un intervalo de dos períodos de longitud 2ʰ y se usa la biyección de paridades. Por otra parte, en Haar, la masa de raíces que aceptan alguna palabra de longitud j y ganancia >K/2 está acotada por E* [1_{gⱼ>K/2}/gⱼ²], sumando cilindros.

En ambos casos, para b=1 o 2,

    Σ_{j>L} E* [(K/gⱼ)^b 1_{gⱼ>K/2}] = o(1).

En efecto K≤X^0,051 para X grande, pues β>0,949. La deriva de log₂ gⱼ bajo P* es (3/4)log₂ 3−1>0,18 por paso. La probabilidad de log₂ gⱼ≤0,16j decrece exponencialmente. Basta aplicar Markov a 2^(0,16j) / gⱼ elevado a una potencia positiva pequeña, cuyo primer momento por paso vale 1 en potencia cero y tiene derivada negativa allí. En el resto sumar (K/2^(0,16j))^b, usando 0,16·3/8>0,051.

Así se pierden o(X/K) índices al cortar las visitas físicas en L y o(K^(−2)) de masa Haar al cortar las ganancias del mismo modo. Para z>AM, A>2, el [máximo de prefijos](ESPERA_MARCAS.md) acota los orígenes hasta h por O(X/(AK)), puesto que algún prefijo directo tiene g>AK/2. En adelante se toma 9/8≤s=z/M≤A con A fijo.

## Qué prefijo inverso ve una raíz de ganancia alta

Para cualquier profundidad fija r y cada palabra inversa w de longitud r, la masa de raíces que admiten una ganancia >D por esa rama es

    π(cilindro de w) π(G>D/g(w)) ∼ c P*(w)/D².

La suma sobre w es asintótica a la masa de la unión. En efecto, para D>(3/2)^r toda palabra ganadora se prolonga más allá de r y la unión es G>D. Por ello el exceso de multiplicidad es o(D^(−2)), también para cualquier subfamilia. No hace falta independencia entre ramas de una raíz.

Bajo P*, para cada j≥0, definir Zⱼ módulo 27 leyendo los bits bⱼ₊₁,bⱼ₊₂,… posteriores a j. Sea rᵢ el número de unos en los primeros i bits. La fórmula es

    Zⱼ = Σ_{i>j} bᵢ·3^(rᵢ₋₁−rⱼ)·2^(j−i)   módulo 27.

Las potencias negativas de dos usan la inversa modular. Solo importan los tres primeros unos posteriores a j, que aparecen casi seguramente. Se cumple Zⱼ=(3^(bⱼ₊₁)Zⱼ₊₁+bⱼ₊₁)/2 módulo 27. En una raíz legal, la misma fórmula determina el residuo del antepasado j en cuanto se han leído esos tres unos.

Por tanto, para restricciones sobre gⱼ y los residuos de los antepasados hasta una fecha fija d, la proporción de raíces de ganancia >D que admiten una rama ganadora con las restricciones tiende a la probabilidad correspondiente bajo P*. Se aplica la partición de longitud r>d, dejando fuera los prefijos con menos de tres unos después de d. Su masa relativa está acotada en el límite por su probabilidad P*, que tiende a cero al hacer crecer r. Se toma primero D→∞ y luego r→∞.

## Filtrar las marcas anteriores

En el orden inverso desde z, exigir que Z₀=20 y que ningún antepasado anterior sea exterior de clase 20. Las fechas cero y uno del orden directo no pueden interferir para X grande porque x≤X y T(x)≤(3X+1)/2. En un prefijo fijo j, el valor real del antepasado difiere de z/gⱼ en menos de 2ʲ por [la fórmula afín](RetornoExcursion.lean). A escala s, la condición límite hasta d es

    Z₀=20,    para 1≤j≤d con Zⱼ=20 se requiere gⱼ≥8s/9.

Los puntos de igualdad en s forman un conjunto finito a d fijo. Más allá de d, una infracción requiere gⱼ<8A/9. Para controlar el error de omitir esas condiciones, tomar las palabras de primer cruce de D en el orden inverso. Bajo P* sus cilindros de bits son disjuntos y cada cilindro ternario cuesta P*(w)/g(w)². Las que han pasado por gⱼ<8A/9 en alguna fecha j>d antes o al cruzar cuestan en conjunto a lo sumo

    D^(−2) Σ_{j>d} P*(gⱼ<8A/9) = O_A(D^(−2) ρ^d),     ρ=(1+√3)/(2√2)<1.

Se usó E* gⱼ^(−1/2)=ρ^j. Basta el primer cruce porque su prefijo ya realiza la ganancia pedida.

## Del cilindro al entero

Para longitud ≤L, una ganancia >z/X basta para dar un antepasado positivo ≤X y es necesaria una ganancia >z/(X+2^L). Toda rama legal desde un entero positivo sigue dando enteros positivos. La corrección relativa 2^L/X tiende a cero. En una subbanda fija a≤s≤b de [9/8,A], se puede usar para la cota inferior D=bK y para la superior D=(a−ε)K con ε>0 pequeño. Para el filtro de d fechas se usan respectivamente las condiciones en b+ε y a−ε, y se omite una banda arbitrariamente estrecha en la frontera 9/8 para la cota inferior.

Todos los sucesos truncados de ganancia y residuos se deciden módulo 3^(L+3), que es o(M). Sobre un intervalo de longitud proporcional a M cada clase aparece su frecuencia Haar con error **relativo** O(3^(L+3)/M), uniforme incluso al reunir clases de frecuencia total pequeña. Las exclusiones por gⱼ<8A/9 tienen la misma propiedad. Así se trasladan al intervalo físico las cotas de masa. La truncación en L solo cuesta o(K^(−2)) según la estimación de palabras largas.

Sumar bandas y refinar la partición, haciendo ε→0. A d fijo hay solo un número finito de saltos en el filtro. Tras dividir por M/K²=X/K, hacer d→∞ usando la cota geométrica y luego A→∞ usando O(1/A). Se obtiene

    c ∫_{9/8}^∞ P*(Z₀=20, gⱼ≥8s/9 siempre que j≥1 y Zⱼ=20) ds/s² = c κ,
    κ = (8/9) E* [1_{Z₀=20} (1−sup_{j≥1: Zⱼ=20} 1/gⱼ)₊].

Un supremo vacío se toma como cero. La condición Z₀=20 ya aporta la restricción de residuo del blanco, por lo que no hay un segundo factor 1/27. La [factorización de κ](FACTOR_MARCAS.md) muestra que es positiva. Queda demostrado el equivalente.

## Controles finitos

    python3 -B control_minimos_escala.py --techos 32 127 1024 16384 262144 1048576 --factores 2 4 8 16 32

El [control](control_minimos_escala.py) coteja el grafo completo con las visitas a 20 módulo 27 y los eventos dos pasos antes. Para X=524288 y M=1048576 hay 8586 mínimos, 8585 primeras marcas distintas hasta h y 5916 hasta L. Para X=262144 bajo el mismo techo no hay visitas exteriores antes o en L. Son controles de las desigualdades finitas. Esos factores fijos no cumplen K→∞ y los ejemplos no miden la constante límite.

La [ley de los dos tiempos](RELOJ_MINIMOS.md) localiza la fecha de la primera caída bajo la elección uniforme de un mínimo.

Al pedir sólo la visibilidad de la componente, la [ventana normal](VENTANA_MARCAS.md) extiende el recuento hasta el exponente crítico y la [ley de marcas altas](ALTURA_MARCAS.md) da el orden posterior.

## Positividad por parada directa

La [parada en la clase ganadora](COMPENSA_TERNARIA.md) demuestra directamente la cota inferior de orden K^(−2). Usando sólo la existencia del límite por renovación y la [segunda identidad de esperanza](MOMENTO_TERNARIO.md), se tiene c>0,3382188. Esta vía permite prescindir de la estimación externa de positividad en las aplicaciones.
