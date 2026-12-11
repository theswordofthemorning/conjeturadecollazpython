# Cigarras. Cotas para las constantes de sincronización y el error de truncación

**Qué se calcula.** En el mapa abreviado de Collatz, una fusión equilibrada exige llegar al mismo valor al mismo tiempo y con el mismo número acumulado de pasos impares. Se muestrea la primera coordenada con la ley uniforme 2-ádica (bits justos independientes). La pareja orientada tiene la forma (X,3ˢX+D), con ventaja inicial s≥0 del segundo contador, D entero. Se llama A al tiempo abreviado de absorción en (0,0). Una salida es un paso iniciado en s=0 con D impar. M cuenta todas las salidas hasta la absorción. Escribimos g(s,D)=E[M] y h(s,D)=s+g(s,D). El teorema 7.2 de Leen afirma que el coeficiente de P(A>t) en la escala 1/√t es 2h/√π. [Leen, §§2 y 7](https://doi.org/10.5281/zenodo.23268751).

| Estado | Papel | Intervalo exterior para E[M] | Intervalo exterior para 2h/√π |
|---|---|---:|---:|
| (0,1) | Dos enteros consecutivos | [5,383; 16,114] | [6,074; 18,182] |
| (2,+1) | Triángulo de Cerdá con H₀ par | [5,994; 21,927] | [9,020; 26,998] |
| (2,−1) | Triángulo de Cerdá con H₀ impar | [6,102; 22,249] | [9,142; 27,362] |
| (1,1) | Menor esperanza entre estados vivos | [3,024; 11,045] | [4,540; 13,591] |

Los extremos para g se certifican como racionales de denominador 1048576. Para convertirlos a coeficientes, las cifras de la tabla se redondean hacia fuera. Los intervalos individuales se solapan. Un [certificado para la diferencia](BRECHA_TRIANGULOS.md) demuestra que la constante de la familia impar es mayor. Ladin estima E[M]≈9,9805 en (0,1); su cálculo usa simulación y extrapolación. Las [dos familias triangulares](VECINDADES_Y_TRIANGULOS.md) corresponden a otras condiciones iniciales. [Ladin, §4](https://doi.org/10.5281/zenodo.24901908). [Cerdá, §8](https://doi.org/10.5281/zenodo.24944215).

## El menor valor de la recompensa futura

En una visita al nivel s≥1 con D impar, los dos movimientos de nivel ±1 son equiprobables. Con D par se espera sin cambiar de nivel. La caminata de direcciones vuelve casi seguramente al nivel uno desde arriba y al cero desde cualquier nivel positivo; las esperas intermedias son finitas. Hasta llegar al nivel uno y obtener un desplazamiento impar no se cobra ninguna salida. En nivel cero con D par no nulo se divide entre dos o se multiplica por 3/2: la valuación baja exactamente uno en cada paso, hasta una salida. La orientación en nivel cero puede intercambiarse.

Sea m el ínfimo de g en los estados positivos de nivel, b el ínfimo en nivel cero no absorbido y w el ínfimo en los estados (1,D) con D impar distinto de 1. Desde estos últimos hay probabilidad 1/2 de bajar a nivel cero con desplazamiento no nulo y 1/2 de subir, de modo que w≥(b+m)/2. Al salir de nivel cero las dos opciones de desplazamiento son (3D+1)/2 y (1−3D)/2. Suman uno y la opción impar nunca es uno para D entero impar. Por tanto b≥1+(w+m)/2. En particular b≥m+4/3 y w≥m+2/3. Como desde cualquier nivel positivo se alcanza el conjunto de estados impares del nivel uno sin salidas, el ínfimo se alcanza en (1,1). El acotamiento superior de la sección siguiente garantiza la finitud. Bajo las dos ramas desde ese estado se obtiene además

    m=g(1,1)=[g(2,+1)+g(2,−1)]/4.

En efecto, la primera mitad de las palabras se absorbe en un paso y la otra llega a (2,2), desde donde el paso siguiente escoge (2,+1) o (2,−1), sin cobrar salidas. La misma identidad, con dos pasos de retraso, vale para las probabilidades de supervivencia finitas. Esto vincula exactamente el menor error futuro por superviviente con las dos familias de Cerdá.

## Una cota efectiva al regresar al nivel cero

Escriba z=D/3ˢ, r=9/10, V(z)=√(4+|z|), W=rˢV(z). Si s>0 y U es el desplazamiento al primer regreso a cero seguido de la espera hasta un desplazamiento impar o absorción, entonces

    E[V(U)] ≤ W + min(17s,167).

Desde una salida en d impar hasta la siguiente, asignando V=0 al estado muerto, se tiene E[V(U)]≤(16/25)V(d)+19. Damos los cálculos para hacer efectivos los lemas 2.4–2.6 de Leen.

- Para D par en nivel positivo las pendientes de z son 1/2 y 3/2, con término aditivo (3^(−s)−1)/2 en la segunda. Por concavidad la parte sin traslación no incrementa V en media. Una traslación e añade a V a lo sumo |e|/4.
- Para D impar en nivel positivo, las dos imágenes normalizadas son z/2+1/(2·3^(s+1)) y 3z/2−1/2. Sin traslaciones, el multiplicador medio de W es S(x)=[r√(1−x/2)+r⁻¹√(1+x/2)]/2 con x=|z|/(4+|z|). La función es cóncava, S(1)≤1 y −1/20≤S′(1)≤0. Por su tangente en 1, [S(x)−1]V(z)≤(1−x)V(z)/20≤2/20. Sumando las traslaciones, el incremento esperado de W es a lo sumo r^(s−1)/6: su coeficiente no supera r·2/20+(r²/18+1/2)/8<1/6. La rama par satisface esa misma cota.
- La caminata simple de direcciones antes de llegar a cero visita el nivel j en media 2min(s,j) veces. Esto resulta de la probabilidad de alcanzarlo y la probabilidad 1/(2j) de no regresar al salir. Cada visita emplea en media a lo sumo e_j+2 pasos físicos, con e_j=v₂(3ʲ−1)≤2+v₂(j). Mientras el desplazamiento es par, por encima o en la valuación e_j hay probabilidad al menos 1/2 de pasar por debajo de ella; una vez debajo se pierde un factor dos por paso. El paso de dirección se incluye.
- La suma de los incrementos queda acotada por un tercio de Σ min(s,j)(4+v₂(j))r^(j−1), j≥1. Al escribir v₂(j)=Σ_{k≥1}1_{2ᵏ|j}, los pesos r^(j−1) en múltiplos de m suman a lo sumo 1/[m(1−r)]. Los pesos j·r^(j−1) suman en esos múltiplos m r^(m−1)/(1−rᵐ)²≤1/[m(1−r)²] por media aritmético-geométrica en 1+r+…+r^(m−1). Resultan las cotas 50s/3 y 500/3. Se detiene primero a tiempo finito y se usa Fatou. En el tramo par en nivel cero V tampoco crece en media por concavidad.
- Al salir de nivel cero el nuevo z es ±d/2+1/6. Por la desigualdad de la raíz cuadrada, V(z)≤V(d)/√2+√(13/6). Por tanto r/√2<16/25 y 50/3+r√(13/6)<19 dan la segunda desigualdad.

## Certificado finito de ambos lados

La barrera propuesta en estados impares de nivel cero es B(d)=28+V(d)/64. Cuando |d|>54000, la desigualdad anterior da 1+E[B(U); U vivo]≤B(d), pues (9/25)V(d)≥83. Para el resto se certifica la comparación con una caja de estados 0≤s≤11, |D|≤131072 y hasta 512 pasos. El presupuesto al parar en un estado vivo e=(s,D) y esperar la siguiente salida es

    B*(e)=28+[min(17s,167)+V(D/3ˢ)]/64.

La espera hasta esa salida no cobra recompensa. Por la cota de retorno, el presupuesto esperado B en el siguiente estado impar vivo es ≤B*(e). La absorción cuesta cero. En la caja se elige parar con este presupuesto o dar un paso, pagar el indicador de salida y promediar los dos presupuestos siguientes. Se toma el mínimo para la cota superior. Fuera de la caja se usa B* en el **hijo real** alcanzado. Para comprobar el inicio de un bloque desde cada d impar del compacto se fuerza un primer paso. El coste superior calculado queda por debajo de B(d) en todos ellos. Por inducción sobre el número de bloques y convergencia monótona, g(0,d)≤B(d) y g(e)≤B*(e) en todo estado vivo. En efecto, cada bloque que continúa avanza al menos un paso y ninguna espera inicial añade una salida. El argumento no presupone que la recompensa total sea integrable.

Para la barrera inferior, proponga m₀=3. En un estado vivo asigne m₀, más 4/3 en nivel cero o más 2/3 en (1,D) impar con D≠1. Al repetir el cálculo se toma el máximo y se redondea hacia abajo. Se fuerza el primer paso en (1,1). Si m<m₀, la política elegida sobrestimaría el valor verdadero a lo sumo en (m₀−m) multiplicado por la probabilidad de seguir vivo al parar, que es ≤1/2 porque la primera rama se absorbe. Su valor calculado en ese estado es ≥m₀, contradiciendo g(1,1)=m. Así m≥3 y todos los extremos inferiores calculados son válidos.

Los promedios usan enteros de escala 2²⁰. Las raíces de los presupuestos se encierran en una malla de paso 1/256 por cuadrados enteros. La mayor diferencia entre el coste forzado y el presupuesto inferior de comparación fue −67757/1048576 (primer máximo en d=−8249). El valor inferior forzado en (1,1) fue 3170953/1048576. Los extremos racionales para las salidas son:

| Estado | Numerador inferior | Numerador superior |
|---|---:|---:|
| (0,1) | 5644688 | 16895910 |
| (1,1) | 3170953 | 11580584 |
| (2,+1) | 6285491 | 22991141 |
| (2,−1) | 6399084 | 23329473 |

## El sesgo a horizonte finito tiene orden inverso a la raíz

Sea M_t el número de salidas en los instantes 0,…,t−1. Escriba p_t=P(A>t), u_t=E[√|z_t|; A>t] y R_t=E[M−M_t]. Condicionando a la historia hasta t, R_t=E[g(S_t,D_t); A>t]. Por tanto, para todo t,

    m p_t ≤ R_t ≤ (28+169/64)p_t + u_t/64.

Las seis ramas dan u_(t+1)≤(97/100)u_t+p_t/2. Para las pendientes 1/2 y 3/2 el factor medio de las raíces es <0,97, y la contribución de las traslaciones es ≤1/2, incluida la rama que intercambia la orientación. En el estado muerto la fuente es cero. La recurrencia permite acotar u_t sólo con p en un instante anterior; por ejemplo, para k≤t se tiene u_t≤0,97ᵏu_(t−k)+(50/3)p_(t−k). En particular u_t→0 si p_t→0. E[M_t], p_t y una cota racional de u_t se obtienen por palabras finitas; refinando la raíz en esa última suma las dos cotas dan un algoritmo convergente para cada constante.

Con el teorema 7.2 de Leen, p_t∼2h/(√π√t) en cada estado vivo fijo. Tomando k=⌊√t⌋, la razón p_(t−k)/p_t tiende a uno y u_(t−k) está acotado. Resulta

    m ≤ liminf R_t/p_t ≤ limsup R_t/p_t ≤ 5933/192.

Así R_t=Θ(t⁻¹ᐟ²). Queda abierta la existencia de un coeficiente único para el error y el control del siguiente término que justificaría una extrapolación a dos plazos. De la misma estimación se deduce que el nivel S_t de una pareja superviviente tiende a infinito en probabilidad: el momento u_t/p_t acota la cola de |z_t|; en un conjunto con S_t y |z_t| ambos acotados hay finitos estados. Desde ellos existe una probabilidad uniforme positiva de absorción en un número fijo de pasos L. La masa que ocupan al tiempo t es O(p_t−p_(t+L))=o(p_t).

## Cuántas veces puede salir una pareja

En la cadena de una salida impar a la siguiente, con cero como cementerio, defina F(d)=g(0,d)+V(d)/560 en los estados vivos, F(0)=0. La identidad E[g(siguiente)]=g(0,d)−1 y la cota de retorno dan

    E[F(siguiente)] ≤ F(d) − [1−19/560 + (9/25)V(d)/560] ≤ (28/29)F(d).

La última desigualdad usa F(d)≤28+(1/64+1/560)V(d). Toda salida viva tiene g≥3+4/3. Partiendo de d=1 la cota verificada para g da F(1)<4(3+4/3). Por iteración se obtiene P_(0,1)(M>k)≤4(28/29)ᵏ para cada k≥0. El contador M y el tiempo físico A tienen colas diferentes. Por ejemplo, cortar **el contador** en L produce un error de media ≤116(28/29)^L, aparte del efecto de un eventual plazo físico.

**Reproducción.** [Programa en C++17](certificar_capacidades.cpp) con perfil `completo`; [cálculo independiente en Python y NumPy](cotejar_capacidades.py) con el mismo perfil. El primero usa el núcleo en seis ramas. El segundo parte de X=0,1 e Y=3ˢX+D y aplica el mapa a ambos para construir sus hijos, incluido el intercambio al cruzarse los contadores. Los dos producen la misma [salida completa](evidencia_capacidades.txt). El perfil `miniatura` permite cotejar bordes con una caja pequeña, sin certificación global. [Lean](CapacidadesCigarras.lean) verifica desigualdades escalares y redondeos; la caminata, la detención, los límites y el cálculo de la caja se justifican por escrito y con esos programas.

El [reanálisis del suplemento de Ladin](MUESTREO_CAPACIDADES.md) usa estas cotas para producir intervalos de muestreo conjuntos para los tres estados.
