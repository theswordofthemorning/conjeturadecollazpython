# Pandas. Una prueba de la igualdad de recuentos con 1535 semillas

## Enunciado y antecedente

Para el mapa abreviado T(x)=x/2 si x es par y T(x)=(3x+1)/2 si es impar, sea F=(x₀,…,xₙ) un tramo finito. Las entradas son x₀,…,xₙ₋₁. Escribimos R(F)=Σ 1/x sobre las entradas impares y ρ(F)=Π(1+1/(3x)) sobre esas mismas entradas. Las sumas vacías valen cero y los productos vacíos uno.

**Teorema.** Si las entradas son enteros distintos mayores que 1, entonces ρ(F)<4. Si todas son al menos 1536, se obtiene R(F)<149/50. En particular, dos enteros consecutivos de igual altura clásica finita tienen idénticos recuentos de operaciones impares y de divisiones por dos.

Nikzad, Frinkle y Bagherzadeh probaron antes la conclusión sobre vecinos y la desigualdad más fuerte ρ(F)<4/3. Usaron registros externos de alturas y residuos, además de su cuenta por bloques. Aquí adaptamos su balance telescópico del apéndice 1C y sustituimos esos dos registros por un certificado entero reproducible. La conclusión sobre vecinos corresponde a la pregunta de Gao de 1993. La [reducción anterior del laboratorio](PANDAS_RESIDUOS.md) conservaba el registro de alturas. [Preprint, teorema 2.22, corolario 3.6 y apéndice 1](https://hexagonmath.org/pdf/2611.00033v1).

Un antecedente adicional es el apéndice B de Lyapunov Weaver, fechado el 22 de noviembre. Para tramos ordinarios simples positivos obtuvo una cota local ≤1,987041505875978 con cobertura intermedia hasta 2³². Nuestro segundo certificado da una constante próxima a 1,99835 y usa un corte de 393216. Los dominios distinguen el reloj y la posible visita a 1. La contribución que aquí se documenta es el procedimiento de certificación y su escala. [Weaver, artículo 196, apéndice B](https://rstation.ai/problems/collatz/papers/196/v1).

## 1. El coste de un bloque

Fijemos B=1536=3·2⁹ y supongamos inicialmente que todas las entradas son ≥B. El extremo final, que podría ser menor que B, es al menos B/2 si el tramo tiene algún paso. El balance de un bloque de x a y con suma R es D=R+4/x−4/y. Es aditivo al concatenar. Sumando los balances de una partición se obtiene R(F)≤Σ max(D,0)+8/B. Para el tramo vacío la conclusión es inmediata.

Para detectar un balance no positivo, desde el principio x de cada bloque usemos uₜ=xₜ(Rₜ+4/x), donde Rₜ es la suma de las entradas impares ya consumidas en ese bloque. Empieza en 4 y el signo del balance es el de uₜ−4. Un paso par lleva u a u/2, y uno impar lleva u a (3+1/xₜ)(u+1)/2. Por tanto domina a u la recursión simbólica v con v₀=4 y ramas

    par    v ↦ v/2
    impar  v ↦ (3+1/B)(v+1)/2.

«Viva hasta m» significa que v₁,…,vₘ son todos **estrictamente** mayores que 4. Cada vez que v cae a 4 o menos, el bloque correspondiente tiene balance no positivo. Un paso par aislado tiene balance negativo. Un paso impar aislado aporta como máximo f/x, donde f=1+4(B+1)/(3B+1). En efecto, xD=1+4(x+1)/(3x+1), decreciente en x.

## 2. Qué se cuenta en una trayectoria fija

Para todo x≥B sea m=⌊log₂(x/3)⌋, de modo que 3·2ᵐ ≤ x < 6·2ᵐ y m≥9. En cada nuevo inicio, si caben m pasos, inspeccionamos su palabra y tomamos el primer bloque con v≤4. Si no lo hay, o faltan pasos, tomamos un paso. La partición termina en el extremo del tramo. Un inicio de balance positivo es impar y se carga una sola vez.

- Si faltan pasos, para cada m hay a lo sumo m posiciones finales. La suma de sus recíprocos es ≤Σₘ≥₉ m/(3·2ᵐ)=2(9+1)/B.
- A lo sumo una entrada impar es múltiplo de 3. Tras ese paso el valor es coprimo con 3 y ambas ramas conservan esta propiedad. Reservamos 1/B para ese inicio.
- Para los demás inicios positivos, su palabra está viva hasta m. Una palabra de longitud m fija a lo sumo un resto u módulo 2ᵐ. En efecto, dos enteros que comparten la palabra satisfacen 2ᵐ(Tᵐ(a)−Tᵐ(b))=3ˢ(a−b), con s el número de unos. Sus candidatos en la franja son b·2ᵐ+u con b=3,4,5. Uno de los tres es múltiplo de 3. Los recíprocos de los dos restantes suman a lo sumo (1/3+1/4)2⁻ᵐ. Las entradas distintas impiden cargar un candidato dos veces.

Sea pₘ la fracción de las 2ᵐ palabras formales vivas. Así, para un tramo individual de cualquier longitud,

    R(F) ≤ 8/B + f · (21/B + (7/12) Σₘ≥₉ pₘ).                       (1)

Las palabras llevan peso 2⁻ᵐ porque contamos clases residuales en una franja. La semilla y las paridades de su órbita son deterministas. El extremo final puede repetir una entrada.

## 3. Lo que queda después del cálculo finito

Para el árbol simbólico exacto iniciado en un estado v≥4, usemos H(v)=32 log₂(v/2). Un hijo muerto tiene coste cero. El valor crudo del hijo par es ≥2 y el del impar es mayor, luego ese reemplazo sólo reduce el coste. La media de los dos costes crudos menos H(v) es

    16 log₂((3+1/B)(1+1/v)/4) ≤ 16 log₂((3+1/B)·5/16) < −1.

La última desigualdad equivale a ((3+1/B)·5/16)¹⁶<1/2. Por inducción en la profundidad d, la suma de las masas vivas en los niveles 0,…,d (incluido el estado inicial) es ≤H(v): se carga una unidad en la raíz y se promedian los costes de los dos subárboles vivos. El caso d=0 vale porque H(v)≥32. Tomar el supremo sobre d incluye todas las profundidades. Esto evita suponer una distribución de tiempos de retorno.

Para acotar pₘ hasta M=256 redondeamos hacia arriba. La rejilla contiene los valores i·2ᵉ/32≥4 con 32≤i<64 y 0≤e≤22. Por cada rama se mata si su imagen cruda es ≤4 y, de otro modo, se elige el menor valor de la rejilla ≥esa imagen. El desborde conserva ambas ramas para el conteo finito. La monotonía garantiza que cada palabra exacta viva se cuenta. Sea nⱼ el número de palabras retenidas al nivel j, con n₀=1.

Se congela cada prefijo en el primer desborde o, si no se produjo antes, en el nivel M si sigue vivo. Los prefijos congelados son disjuntos y su masa total es n_M/2ᴹ. En un primer desborde el valor exacto está acotado por la imagen impar del mayor nodo ordinario; ésta es <2³². También vale esa cota en el último nivel ordinario. Toda continuación exacta viva de un prefijo congelado tiene masa acumulada relativa ≤32 log₂(2³²/2)<1024, incluida la raíz si sigue viva. Por tanto,

    Σₘ≥₉ pₘ ≤ Σ₉≤ⱼ<₂₅₆ nⱼ/2ʲ + 1024 n₂₅₆/2²⁵⁶ < 54/25.             (2)

El lado computado en (2) tiene denominador común 2²⁵⁶ y numerador
`249982878307746985908568857744907729761921069091393570381212666045617295669518`.
El certificado lo calcula por propagación de conteos y por costes hacia atrás, con dos procedimientos de redondeo. La comparación en (1) con el numerador exacto da R(F)<149/50<3. Incluso sustituir por 54/25 en (1) da menos de 149/50.

## 4. El extremo bajo y los dos recuentos

Se corta F la primera vez que alcanza un valor <B, si lo hace. Los 1535 enteros de 1 a B−1 llegan a 1. Sus residuos completos se calcularon como 2ᴱ/(3ᴼ n), con E el número de pasos abreviados y O el número de entradas impares. El máximo es 2⁶¹/(3³²·993)<4/3, sólo en 993. Se cotejó por separado el producto de factores con las operaciones del mapa clásico. El tramo que empieza en la primera entrada baja es un prefijo de esa llegada a 1, pues todas las entradas de F son >1. Sus factores son ≥1. El prefijo alto tiene residuo ≤exp(R/3)<e<3. Esto da ρ(F)<4, también cuando uno de los dos factores está vacío.

Antes de la primera llegada a 1, la altura clásica es h=E+O y ρ(n)=2ʰ/(6ᴼ n). Si n≥2 y n+1 tienen la misma h, entonces

    6^(O(n)−O(n+1)) = ((n+1)/n)·ρ(n+1)/ρ(n).

El lado derecho es estrictamente mayor que 1/6 y menor que 6, pues 1≤ρ<4 y (n+1)/n≤3/2. La única potencia entera de 6 ahí es 1. Por consiguiente coinciden O y E. Las alturas de 1 y 2 son 0 y 1. Esta deducción incluye a todo par que cumpla la hipótesis de altura finita. La existencia de esa altura para cada entero sigue abierta.

## 5. Un segundo certificado permite recuperar cada recuento

**Refinamiento.** Para el mismo dominio de tramos, 1≤ρ(F)<2. Para F de a a z se cumplen

    E = ⌈log₂(3ᴼ a/z)⌉,                 O = ⌊log₃(2ᴱ z/a)⌋.

En efecto, ρ=2ᴱz/(3ᴼa), de modo que 3ᴼa ≤ 2ᴱz < 2·3ᴼa. La primera fórmula incluye el caso de igualdad por la izquierda. Para la segunda se usa 2<3. Se pueden evaluar ambos recuentos por comparación de enteros. Por ejemplo, de 12 a 1 hay O=2 operaciones impares. Como 64<108≤128, son E=7 divisiones y h=9. Si dos tramos de la misma altura clásica terminan en el mismo z y sus inicios cumplen a≤b≤3a, tienen idénticos recuentos: en la comparación de la sección 4 el factor b/a es ≤3 y ambos residuos pertenecen a [1,2).

Usamos B=393216=3·2¹⁷, λ=5 en lugar de 4, escala Q=256 y M=384. La rejilla consta de i·2ᵉ/Q≥λ para Q≤i<2Q y 0≤e≤22. En la sección 1 se reemplaza 4 por λ en el balance y en el umbral, con f=1+λ(B+1)/(3B+1). El coste H(v)=32 log₂(v/2) sigue válido: ((3+1/B)(1+1/λ)/4)¹⁶<1/2 y el mayor valor en un primer desborde sigue siendo <2³². Sea K=17.

Para m entre K y M−1, fijemos sólo los primeros d=m−3 bits de la palabra. Determinan un resto u módulo 2ᵈ, elegido entre 0 y 2ᵈ−1. Los candidatos son

    x=(8b+h)2ᵈ+u,           b∈{3,4,5},  h∈{0,…,7}.

Existe una única clase c módulo 3 de 8b+h que da x múltiplo de 3. Para un mismo h, los tres candidatos tienen la misma palabra de m bits. Los ocho valores de h dan palabras distintas por la inyección de la sección 2. Si t de las ocho extensiones sobreviven al redondear, a lo sumo t valores de h contribuyen. Para cada c,h ponemos

    w(c,h)=Σ 8/(8b+h),       suma sobre b∈{3,4,5} con 8b+h ≢ c (mod 3).

El presupuesto por prefijo es 2⁻ᵐW(t), donde W(t) es el máximo sobre c de la suma de los t mayores w(c,h). Basta tomar los mayores aun sin conocer qué h realizan las extensiones vivas. Las ausencias de prefijo, repeticiones prohibidas y extremos del tramo sólo pueden reducir el cobro.

Sea Z_d(s) el número de prefijos redondeados vivos en el estado s tras d pasos, incluyendo el desborde. Sea t(s) el número de extensiones redondeadas vivas de longitud tres desde s. En (1) se reemplaza (7/12)Σpₘ por

    Σ_{m=K}^{M−1} 2⁻ᵐ Σ_s Z_{m−3}(s) W(t(s))  +  (7/12)·1024·n_M/2ᴹ.

En la frontera se usan (2K+3)/B y 2λ/B en lugar de 21/B y 8/B. El primer término se calcula por enteros en ambos sentidos del árbol. El segundo se justifica por los prefijos congelados de la sección 3, volviendo al peso por palabra completa. Se obtiene R(F)<7/5 en el tramo alto. Para las 393215 semillas inferiores se comprobaron los dos recuentos tanto por descenso inductivo como por el mapa impar acelerado. Su residuo máximo sigue siendo 2⁶¹/(3³²·993), alcanzado exactamente en 993·2ⁱ para 0≤i≤8.

Finalmente, para t=7/15, exp(t) ≤ Σ_{j=0}^6 tʲ/j! + (t⁷/7!)/(1−t/8), por comparación de cocientes. El producto de esa fracción por el máximo bajo es 212980089612962398803977043968/106578084648071790924328828125 < 2. Ello deja una separación estricta uniforme, incluso al tomar un límite de prefijos sin repetición. La cota publicada 4/3 es más fina. Los [mínimos de sufijo](PANDAS_MINIMOS_SUFIJO.md) dan después 73/40 con el mismo corte y 5/3 con una cobertura intermedia. Queda abierta aquí la cota de 4/3 en todos los tramos.

## Reproducción y alcance formal

Desde la raíz del repositorio se ejecutan

    python3 -B depuracion/revision20261209/verificar_balance_pandas.py
    python3 -B depuracion/revision20261209/verificar_residuo_dos.py
    python3 -B depuracion/revision20261209/verificar_pandas_impares.py --maximo 1535 --umbral 1536 --pasos 1000

El primero comprueba también todas las palabras hasta longitud 12 por realización orbital y aritmética racional directa. El certificado del umbral dos contrasta W con todos los subconjuntos de ocho elementos y coteja las dos cronologías de las 393215 semillas. El último programa recorre ambos mapas y compara identidades de producto. [Certificado del umbral cuatro](verificar_balance_pandas.py), [certificado del umbral dos](verificar_residuo_dos.py) y [cotejo de la base](verificar_pandas_impares.py).

El [puente final de Pandas](../pandas20260930/Pandas.lean) ya estaba formalizado. Se recompilaron también los [núcleos de balance y unicidad](PandasBalance.lean) en Lean 4.32.2. La cobertura de palabras, el paso logarítmico, la conexión orbital y la evaluación del certificado tienen prueba escrita o aritmética reproducible; su cadena completa queda por formalizar. Revisión humana y comparación de prioridad pendientes.
