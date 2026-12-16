# Ratón, Leonas, Cigarras y Vicuñas · El menor visitante del prefijo alto

16 de diciembre de 2026 · [Prefijo impar](PREFIJO_IMPAR.md) · [Inducción](FALLO_MENOR.md) · [Ganancia inversa](../revision20261210/COLA_EXACTA_GANANCIA.md) · [Evidencia](evidencia_entrada_externa.txt)

**Para al menos 2^(0,914h) orígenes de cada franja suficientemente alta, el menor visitante que alcanza cualquier sitio de los primeros h pasos en hasta ⌊h/100⌋ pasos propios es exactamente (2x−1)/3.** Es la entrada inmediata. En esos mismos orígenes x nunca baja de sí mismo hasta h ni se reúne a dos relojes hasta h con ninguno de sus primeros ⌊(log₂ h)/4⌋ sitios posteriores de R.

En positivos, T divide por dos el par y lleva el impar a (3n+1)/2, sin parar en 1. Sean h entero, 2ʰ≤k<2^(h+1), x=9k+2, R(x)=9x+2. Escribir

    L(x,h,m) = min {z>0 : Tʲ(z)=Tᵗ(x), 0≤j≤m, 0≤t≤h}.

Se incluyen los relojes cero. Para m≥1 siempre L≤(2x−1)/3=6k+1. Si 1≤m=o(h), el número de x con las tres propiedades anteriores, sustituyendo ⌊h/100⌋ por m, es 2^((H₂(log₃ 2)+o(1))h). Se cuenta el origen una sola vez.

## 1. Un conjunto de restos ternarios que sirve para toda la racha

Fijar m≥1. En una racha de entradas impares el sitio en t es Yₜ=(3/2)ᵗ(x+1)−1. En este apartado tratar las fracciones de denominador potencia de dos por congruencias módulo potencias de tres. Para cada t≥0 se miran las palabras inversas desde Yₜ de longitud j≤m. Cada paso par dobla y cada paso impar envía y a (2y−1)/3 cuando y≡2 módulo 3. La ganancia directa de la palabra con w impares es G=3ʷ/2ʲ.

Cuando t>0 exigir que el primer paso inverso sea par. Si un visitante llega por un impar, la unicidad del antecesor impar permite retroceder simultáneamente en los dos caminos. En el apartado 3 se aplica esta observación a la primera entrada física.

**Lema.** Para k uniforme módulo 3ᵐ, la fracción que admite en algún t una palabra de este tipo con G>(3/2)^(t+1) es ≤191/200. Las congruencias necesarias sólo consumen una cifra ternaria por impar. Sólo hay que considerar t<j. Se permite dependencia arbitraria entre palabras y entre fechas.

### Después del prefijo inverso

Hace falta superar t+1 impares. Cortar la palabra justo al consumir el impar número t+1. Si se usaron E pares, la ganancia restante debe superar 2ᴱ.

En un destino uniforme en las cifras ternarias necesarias, el riesgo de alguna palabra de ganancia >B≥1 es ≤1/B². En efecto, para cada palabra de primer cruce con w impares la probabilidad de legalidad es 3^(−w). Se obtiene imponiendo una cifra por impar, ya que el coeficiente restante es una unidad tras consumirla. Al multiplicar por G² queda (3/4)ʷ(1/4)^(j−w). La suma es ≤1 porque las palabras de primer cruce no se prolongan unas a otras. Es la cuenta de [Vicuñas](../revision20261210/COLA_EXACTA_GANANCIA.md) a horizonte finito.

Si el destino tiene **una cifra inicial fija** y las siguientes libres, separar por la cantidad g de pares antes del primer impar. Si el resto es 1, g debe ser impar. Si es 2, g debe ser par. Si es cero no se puede dar el paso impar. Tras esa primera división por tres se recupera la uniformidad. Incluyendo la posibilidad de cruzar en esa misma división, la cota es

    B^(−2) · (9/4) Σ_g 4^(−g).

El factor es 3/5 en la primera clase y 12/5 en la segunda. Para un umbral residual menor que uno basta acotar la probabilidad por uno.

### Cuánto cuestan los prefijos inversos

Se tiene Yₜ=−1+3^(t+1)(3k+1)/2ᵗ. Por ello la legalidad de los primeros t+1 impares se lee en el centro −1. Si terminan en −W al aplicarlos al centro, el destino verdadero al corte es

    −W + 2^(E+1)(3k+1).

Tiene la primera cifra fija y m cifras libres a continuación. Cuando t=0 y el primer paso inverso es impar, W=1, E=0 y el destino es 6k+1. Se carga 3/5. En todas las demás posibilidades el primer paso inverso es par. Cargar (12/5)·4^(−E) por prefijo.

Cada prefijo termina en un impar y determina su única fecha t por el número de impares. Vamos a sumar 4^(−E) sobre todos los prefijos que empiezan por par, sin tope de longitud. Agrupar g pares y el impar que les sigue. Desde la magnitud W del centro negativo se pasa a

    W' = (2^(g+1)W+1)/3,    con factor 4^(−g).

Para W≡1 módulo 3 se admiten g pares, para W≡2 se admiten g impares y en múltiplos de tres no hay hijos. Fuera de W=1, todos los hijos tienen magnitud al menos dos.

Desde W≥2, incluyendo el nodo inicial con peso uno, la suma de pesos del árbol está acotada por A(W)/90, donde

    A(3)=90,    A(5)=414,    A(W)=135W en los demás casos.

En efecto, con C(W)=120W+48, para W≡1 módulo 3 la suma sobre g pares de 135W'·4^(−g) es C(W). Se puede usar 16·135·(2W+1)/3+C(4W)=16C(W). Para controlar A se conserva el primer hijo exacto. Las desigualdades que bastan son

    90 + A((2W+1)/3) + C(4W)/16 ≤ A(W)     si W≡1,
    90 + C(2W)/4 ≤ A(W)                     si W≡2,
    90 ≤ A(W)                               siempre.

Se comprueban separando 3,4,5,7 y las restantes clases. [EntradaExterna.lean](EntradaExterna.lean) verifica las desigualdades y su uso para cualquier truncamiento finito de los hijos. Inducir en la profundidad del árbol truncado y aumentar ambos topes prueba la cota.

Desde W=1 se exigen g pares positivos. Para g=2 el hijo es 3 y los g≥4 cuestan a lo sumo C(16)/256 en la misma escala. En consecuencia

    Σ 4^(−E) ≤ (A(3)/16+C(16)/256)/90 = 71/480,
    3/5 + (12/5) · 71/480 = 191/200.

Esto demuestra el lema. Basta fijar uno de los restos de k que quedan libres para el m elegido.

## 2. Orígenes positivos que realizan ese resto

Tomar primero m=⌊h/100⌋, n=⌊0,984h⌋, s=⌈0,011h⌉. En la franja hay al menos 2ⁿ valores consecutivos del parámetro u en k=k₀+3ᵐu, porque 3ᵐ2ⁿ≤2ʰ por 3⁵<2⁸. Elegir un bloque de 2ⁿ. Como la pendiente de x es impar, las n paridades recorren todas las palabras. Se usa la misma ley en todos los saltos. Fijar s impares iniciales y dar probabilidad p=643/1000 a cada impar restante hasta n, independientemente. No se asigna ley alguna después de n.

Poner D=⌊(log₂ h)/4⌋. El [prefijo negativo](PREFIJO_IMPAR.md#2-un-solo-prefijo-para-colocar-a-todos-los-visitantes-por-debajo-en-peso) funciona porque s supera a (4D+1)(2^(3D)−1) para h grande. Con Jₜ=wₜ(x)−2d−wₜ(Rᵈ(x)), donde wₜ cuenta las t entradas antes del iterado t, queda Jₛ≥5 en d=1 y Jₛ≥d en 2≤d≤D. El riesgo total de tocar cero hasta n es ≤(3/5)⁵+9/10<1.

### Cómo conservar el signo en los bits que faltan

Para p entre log₃ 2 y 2/3, incluido el p elegido, se puede asegurar Jₙ>0,02h simultáneamente, salvo los contactos con cero y o(1) de masa. Damos la estimación para que el cambio de ley quede explícito. Con J=i>0 escribir Tᵗ(x)=3ⁱ Tᵗ(Rᵈ(x))+b. En una discordancia se sube con p, se baja con 1−p y se conoce si habrá discordancia antes de leer el bit.

Sea eᵢ=ν₂(3ⁱ−1), e₀=0. Usar U(i,b)=ν₂(b) cuando ν₂(b)<eᵢ y eᵢ+2 en los demás casos, con U(0,b)=0. En concordancia la espera presupuestada disminuye al menos uno en media por la [cuenta de valoración alta](CONTINUACION_REAL.md#las-desigualdades-locales), pues las dos probabilidades son ≥1/3. En discordancia U es cero y 1+E U siguiente es ≤Fᵢ=p(3+eᵢ₊₁)+(1−p)(3+eᵢ₋₁). La suma de Fᵢ hasta b₀ es (11/2)b₀+O(log(b₀+2)), por eᵢ=1 en impares y 2+ν₂(i) en pares.

Con g₀=0, pgᵢ−(1−p)gᵢ₋₁=Fᵢ, P(j)=Σ_{0≤i<j}gᵢ, el potencial P−U gana al menos uno en media por paso físico. P(j)=(11/2)j/(2p−1)+O(log(j+2)). Parar en cero o M=⌊0,03h⌋. Se empieza por debajo de M porque Jₛ≤s. El término lineal en M es ≤0,66h por p>5/8. Hay n−s≥0,97h pasos para h grande. El [cuarto momento](CONTINUACION_REAL.md#tiempo-de-llegada) descarta agotar el tiempo con riesgo O((1+log h)⁴/h²) por d. Tras llegar a M el riesgo de volver a ⌊0,02h⌋ es ≤(3/5)^(M−⌊0,02h⌋). Ambas pérdidas suman o(1). Como h−n<0,02h para h grande, Jₕ>0 en todas las distancias admitidas.

### Altura y número de palabras

Fuera de o(1) de masa los pesos desde s hasta n difieren de s+p(t−s) en ≤h^(4/5) por el segundo momento maximal. En particular wₙ(x)≥0,636h para h grande. Para s≤t≤n la cota inferior de log₂(Tᵗ(x)/x) es al menos s log₂(3/2)−O(h^(4/5)), porque p log₂ 3>1. Para n≤t≤h es al menos (0,636 log₂ 3−1)h>0,008h, usando 3^636>2^1008. Ambos márgenes superan m log₂(3/2). Por tanto desde s hasta h el sitio excede x(3/2)ᵐ. Antes de s el origen crece en cada paso.

Cada palabra retenida tiene masa 2^(−(0,973 H₂(p)+o(1))h) bajo la ley condicionada. El exponente es mayor que 0,914 porque 1000^1000>2^940·643^643·357^357 y 0,973·0,940>0,914. Queda una masa positiva. Volviendo al recuento uniforme de la franja completa, descartar los visitantes de peso menor que h/4 cuesta ≤D·2^(5h/6). La [separación logarítmica](CONTINUACION_REAL.md#3-reunión-física-y-recuento) fuerza que toda reunión a dos relojes dentro de h se conserve con pesos ajustados hasta h, en contra de Jₕ>0. Quedan al menos 2^(0,914h) orígenes para h suficientemente grande.

## 3. Del peso formal al menor visitante real

Sea z≤(2x−1)/3 que visita algún sitio hasta h mediante j≤m pasos. Tomar la menor fecha t del origen con tal visita desde z. Debe ser t<s porque Tʲ(z)≤(3/2)ʲ(z+1) y los sitios posteriores son demasiado altos. Además j>t por la misma cota y Tᵗ(x)≥(3/2)ᵗx. Cuando t>0 la última entrada del visitante es par por minimalidad de t.

La palabra del visitante cumple G≤G₀=(3/2)^(t+1) por el lema ternario. Si G<G₀, entonces G₀/G≥1+6^(−m) al comparar enteros, pues t+1≤j≤m. Por composición afín Tʲ(z)≤G(z+2ʲ). En cambio Tᵗ(x)≥G₀·2x/3. Como 2ᵐ<(2x/3)6^(−m) para h grande, se contradice la igualdad. En el empate, factorizando potencias se obtiene w=j=t+1. Todos los pasos son impares, luego t=0 y z=(2x−1)/3. Este visitante existe, lo cual prueba el mínimo exacto.

## 4. Relojes sublineales y alcance

Para cualquier 1≤m=o(h) elegir n=h−2m y s=⌈h^(9/10)⌉+4m. Funciona el mismo bloque por 3ᵐ≤4ᵐ. Para cada p fijo entre log₃ 2 y 2/3, el margen en n y hasta h es lineal en h y supera m log₂(3/2). Desde s hasta n el exceso inicial (s−m)log₂(3/2) absorbe el error. El recuento da exponente inferior H₂(p) y se hace tender p hacia log₃ 2. La cota superior para los orígenes que no bajan viene del [peso alto](PREFIJO_IMPAR.md#1-por-qué-no-puede-haber-más).

El representante 6k+1 ya es menor que x, pero supera el corte 12(z+1)≤x de la [inducción en la progresión](FALLO_MENOR.md). Estos ejemplos excluyen que baste buscar para x todos los visitantes hasta ese corte, con h pasos del origen y ⌊h/100⌋ del visitante, incluso al admitir también las reuniones indicadas. Quedan abiertas las visitas con relojes mayores. El [uso de reuniones anteriores](CONSULTA_ANTERIOR.md) permite tratar una progresión incluso con este obstáculo. El exponente de esta barrera no es una cota para separaciones permanentes.

## 5. Control independiente

[El programa](control_entrada_externa.py) obtiene las clases prohibidas por composición directa y en sentido inverso. Para m=20 la unión de 1193 clases disjuntas tiene proporción 73393/177147 entre los restos de k. Para 1≤m≤8 se construye además un origen positivo grande con m entradas impares por cada resto y se recorre su árbol de antepasadas. En m=8 mejoran la entrada inmediata 2430 de los 6561 ejemplos. Son contrastes finitos.

Lean verifica las cotas del árbol truncado, las comparaciones de potencia y el presupuesto de 191/200. Las probabilidades, la inducción sobre la profundidad con esas filas, la aplicación a las visitas y el recuento son pruebas escritas. La sección de dos relojes usa la misma estimación externa que la continuación real. Para reproducir desde esta carpeta,

    lean --version
    lean EntradaExterna.lean
    python3 -B control_entrada_externa.py --plazos 0 1 2 3 4 5 6 7 8 10 12 15 18 20 --fisico 8
