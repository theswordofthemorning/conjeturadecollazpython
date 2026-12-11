# Perdices. El tiempo de espera de una vuelta precisa

Una fuga que permaneciera bajo una envolvente cuadrática tendría que producir vueltas a enteros muy cercanos. En ciertas escalas, en una misma franja visitada muchas veces, **casi todas las entradas** tendrían otra entrada próxima. El primer retorno de esa clase tardaría Q^{1+o(1)} pasos para una tolerancia relativa 1/(4Q). Dos visitas así pueden compartir además un número creciente de paridades posteriores. Aquí «casi todas» es una proporción de fechas en un solo recorrido.

## Dos cuentas finitas

Use T(x)=x/2 si x es par y (3x+1)/2 si es impar. Sean x₀,…,x_M enteros positivos distintos de un mismo tramo y Q≥3 denominador convergente de p=log₃2. Dos valores x,y son próximos si 4Q|y−x|≤min(x,y).

**1. Pocas fechas admiten una vuelta antes de Q.** Ponga w_t=log₃(1+1/(3x_t)) si la salida t es impar, y w_t=0 si es par. Si i+h≤M, 1≤h<Q y x_i,x_(i+h) son próximos, entonces

    Σ_(i≤t<i+h) w_t ≥ 1/(4Q).

En efecto, si s cuenta los impares intermedios, log₃(x_(i+h)/x_i)=s−hp+Σ w_t. La proximidad hace que el valor absoluto del miembro izquierdo sea ≤log₃(1+1/(4Q))<1/(4Q). La distancia de hp al entero más próximo supera 1/(2Q) por la [separación de los convergentes](MEDIA_LLEGADAS_COMUNES.md#demostración). La corrección es no negativa, así que s−hp debe ser negativo y el coste anunciado es necesario.

Además, la vuelta tiene que pasar por **una salida impar de valor menor que 4Qh/(3 ln 3)**. Si todas las impares alcanzaran ese umbral, log₃(1+1/(3x))<1/(3x ln 3) haría el coste total estrictamente menor que 1/(4Q). Es una versión finita de la condición de recuperación en estos relojes.

Escoja una vuelta por cada fecha que la admite. Cada salida t pertenece a lo sumo a Q−1 de las ventanas seleccionadas. Su número K cumple

    K ≤ 4Q(Q−1) Σ_(0≤t<M) w_t ≤ 4Q(Q−1)(1+ln M)/(3 ln 3).

La segunda cota suma inversos de M enteros positivos distintos. Se puede incluso contar sobre la unión de las ventanas, que contiene a lo sumo QK salidas. Esto da K=O(Q² ln Q) independientemente de M. Para K>0 se obtiene t=K/Q²≤4(1+3 ln Q+ln t)/(3 ln 3), que implica t=O(ln Q). En una órbita positiva inyectiva infinita, [Pandas](../revision20261209/PANDAS_FUGA.md) da Σw_t<log₃(19/16). Entonces K<4Q(Q−1)log₃(19/16) incluso contando la órbita entera. De hecho K=o(Q²) al crecer Q: un prefijo fijo aporta a lo sumo su longitud y la suma de pesos de la cola tiende a cero.

**2. Muchas fechas tienen una vuelta antes de H.** Sea I=[X,3X), X>0 real. Tome cualquier lista E de fechas de entrada en I desde fuera, entre 1 y M−r, con r≥0 entero. Para enteros H≥1 etiquete cada entrada por

    (⌊4Q(x_i−X)/X⌋, x_i mod 2ʳ).

Hay a lo sumo B=8Q·2ʳ etiquetas. Dentro de cada una la diferencia de alturas es menor que X/(4Q). En la lista ordenada de una etiqueta, la suma de las esperas hasta la siguiente aparición es a lo sumo M. A lo sumo M/H esperas superan H y una última fecha carece de sucesora. Salvo a lo sumo B(1+M/H) fechas en toda la lista, existe por tanto otra entrada j con 1≤j−i≤H, próximos x_i,x_j e iguales restos módulo 2ʳ.

Para esos dos enteros también son próximos x_(i+l),x_(j+l) para **todo** 0≤l≤r. Ordene las semillas como x≤y. La coincidencia módulo 2ʳ garantiza la misma palabra de l pasos. Su acción común es z↦az+b, con a>0, b≥0. Por tanto (Tˡ(y)−Tˡ(x))/Tˡ(x)≤(y−x)/x. Los pasos desplazados permanecen dentro del tramo observado, aunque sus alturas salgan de la franja. [Traslado exacto en el repositorio](../revision20261209/VicunasCorte.lean).

## Aplicación a un bloque largo

Tome Q→∞ por denominadores convergentes, M=⌈Q²(ln Q)⁴⌉, r=⌊log₂(ln Q)⌋ y H=⌈Q(ln Q)⁴⌉. Se consideran tramos inyectivos de M pasos con máximo U≤M^{2+o(1)}. Para una sola fuga x_t≤A(t+1)² eventualmente, sirven los tramos con índices de M a 2M.

En cada tramo largo, los [cruces de escala](CRUCES_DE_ESCALA.md) aseguran una franja de la rejilla [3ˡ,3ˡ⁺¹) con al menos cM/ln U entradas para una constante absoluta c>0. También se puede escoger **cualquier** franja que alcance ese orden, con c fijo. Al descartar las últimas r fechas se pierden a lo sumo r entradas. La primera cuenta elimina O(Q² ln Q) fechas y la segunda O(Q ln Q+M/(ln Q)³). Ambas cantidades son o(M/ln U), puesto que ln U es de orden ln Q.

Para una proporción que tiende a uno en esa franja hay un primer retorno posterior a una entrada próxima con el mismo resto módulo 2ʳ, dentro del tramo, y su espera h cumple

    Q ≤ h ≤ ⌈Q(ln Q)⁴⌉,       log h / log Q → 1.

La desigualdad inferior vale incluso al buscar cualquier destino próximo, sin exigir que sea entrada ni que concuerden los restos. La garantía superior proporciona r+1 pares próximos con el mismo desfase h. Se puede elegir cualquier r=o(log Q), tomando H=⌈Q·2ʳ(ln Q)³⌉ para conservar el mismo exponente temporal. Los bloques y las franjas pueden cambiar al cambiar Q.

Como U≤Q^{4+o(1)}, para cada ε<1/4 fijo se tiene |y−x|≤x/(4Q)≤x^{1−ε} en todos esos pares, también después de desplazarlos. Para fechas típicas el valor x crece. Más precisamente, entre las entradas a una franja de tamaño ≫M/ln U se pueden descartar las de valor inferior a M/(ln M)² y seguir perdiendo sólo una proporción nula por inyectividad. Entonces x^{1/4−o(1)}≤h≤x^{1/2+o(1)}. La condición de retorno preciso sí se alcanza. El teorema externo que además exige tiempo subpolinómico no se activa en estas fechas típicas. Queda investigar las fechas excepcionales de coste positivo.

[Aplicación al coste en fragmentos](FRAGMENTOS_EN_RETORNOS.md) · [Lemas Lean sobre el solapamiento, las esperas y la precisión](RelojRetornosPrecisos.lean) · [Cotejo](cotejar_reloj_retornos.py) · [Evidencia](evidencia_reloj_retornos.txt).

Para fechas en orden monótono se obtiene además una [cota para los mínimos futuros](CADENAS_Y_MINIMOS_FUTUROS.md) que permite salir de la franja entre visitas.
