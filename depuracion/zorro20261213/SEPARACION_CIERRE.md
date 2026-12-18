# Ratón, Leonas, Cigarras y Vicuñas · Muchos intervalos para un mismo paso

17 de diciembre de 2026 · C259, B250 y A249 · [Cierre con un intervalo](CIERRE_UNIFORME.md)

## C259 · Un exceso que puede crecer como potencia de la altura

Se mantiene la [población de C258](CIERRE_UNIFORME.md#c258--dar-más-de-h-pasos-sin-fijar-el-exceso). T en positivos divide al par por dos y transforma al impar en (3x+1)/2, aun después de 1. B(h,C) cuenta los p≡3,5,7 módulo 8 en [2^h,2^(h+1)) desde cuyo origen derecho 81p+20 no se lee una hoja de código inferior a 2p+1 en ninguna fecha desde cero hasta h+C inclusive. Se permiten las bajadas P,D,R,V sin consumir fechas. Escribir β=H₂(log₃2).

**Existen a,b,L positivos absolutos tales que para h≥L(1+C)^(3/2), con C entero no negativo,**

    a · 2^(βh−b(1+C)^(3/2)) / h^(3/2) ≤ B(h,C) ≤ (1/a) · 2^(βh) / h^(3/2).

Por consiguiente, para C=o(h^(2/3)) hay 2^(βh+o(h)) fallos. Esto incluye C=⌊√h⌋ y también ⌊log₂ h⌋ en **todas** las alturas suficientemente grandes. Compárese con [la construcción de una demora logarítmica](DEMORA_LOGARITMICA.md) en una sucesión de alturas. Aquí la prueba es de recuento. Para C fijo se recupera el orden de [C257](COLA_CODIGO.md).

La clave es mejorar el número k de bits que se reservan para el cierre. Se probará que k=O((1+C)^(3/2)) basta para que, **para todo inicio positivo B y todo paso impar positivo d**, exista 0≤i<2^k con

    T^(k+C)(B+di) ≡ 11 módulo 16.                                           (1)

El [argumento uniforme de la cola](CIERRE_UNIFORME.md#constantes-uniformes-para-la-cola) sólo usa esta propiedad y paga O(k+C+1) bits en el comienzo y el final. Al sustituir k se obtiene la cota anunciada.

## B250 · Construcción de muchos intervalos

Para C<13 usar el [cierre anterior](CIERRE_UNIFORME.md#b249--cierre-sin-elegir-el-peso-de-la-palabra-central). En lo que sigue C≥13. Sea U=2^C, D=16U y tomar

    k=100·2^24·(C+4)·⌈√C⌉,    M=2^k D,    r=4k/5,    J=7k/10.

Se utilizan sólo que k es múltiplo de cien, k≥20(C+2) y, para el segundo momento final, que hay bastantes posiciones. Se dejan las primeras r cifras para fabricar los intervalos. Quedan N=2^(k−r) intentos por intervalo. Su módulo es M'=M/2^r=DN.

### 1. Un conjunto de términos aditivos con peso común

Sea l=C−12. Tomar todas las palabras binarias de longitud l con el mismo peso en el recuento. Para una palabra de w impares definir b por la [fórmula afín](COLA_CODIGO.md#b248--la-cota-superior), con numerador 3^w x+b. Hay un peso w para el que se pueden guardar al menos

    P ≥ 2^l / (6√l)

palabras distintas con b≤U. En efecto, si Z es b dividido por dos elevado a la longitud actual, el paso siguiente da Z/2 o (3Z+1)/2. Empezando en cero,

    E√Z_nueva ≤ (1+√3)/(2√2) · E√Z + 1/(2√2) ≤ 12

por inducción. Así Pr(b>U)≤12/64. El peso queda a distancia a lo sumo √l de l/2 salvo probabilidad ≤1/4 por la varianza binomial. Queda más de la mitad entre a lo sumo 3√l pesos. A peso fijo los b son distintos por [la inyección de las palabras](VentanaTernaria.lean).

### 2. Una separación simultánea en el círculo

Fijar el mismo d impar de (1). Poner q_s=(d·3^s)^(-1) módulo M y x_s=2^(s−w) q_s/M, para w≤s≤w+J. Usar ‖·‖ para la distancia al entero más cercano. Afirmamos que **existe s** tal que

    ‖m x_s‖ > 2/D     para todo 1≤m≤U.                                       (2)

En caso contrario, para cada s escribir x_s=a_s/m_s+e_s, con 1≤m_s≤U y |m_s e_s|≤2/D. Como 3x_(s+1)−2x_s es entero, también lo es

    m_s m_(s+1) · (3e_(s+1)−2e_s).

Tiene valor absoluto a lo sumo 10U/D<1, por lo que se anula. En particular, si A_s=M m_s e_s, todos los A_s son enteros y

    3^J A_(w+J) m_w = 2^J A_w m_(w+J).

A_w es distinto de cero pues q_w es impar y m_w<M. Resulta 3^J≤|A_w| m_(w+J)≤2^(k+1+C). Es imposible porque 3^7>2^11 y k≥20(C+2). [SeparacionCierre.separacion](SeparacionCierre.lean) verifica (2) para una sucesión de numeradores enteros Xᵢ con 3Xᵢ₊₁≡2Xᵢ módulo M y sin anulación inicial por los multiplicadores permitidos. Se aplica con Xᵢ=2^i q_(w+i) y con k/10 como parámetro de la formalización. El umbral en numeradores es 2^(k+1), que al dividir por M da 2/D. [Axiomas](evidencia_lean_separacion_cierre.txt).

### 3. Variar la palabra sin cambiar el paso final

Conservar el s de (2). Para cada j desde s hasta s+k/20−1 construir P palabras de longitud r con j impares en este orden.

1. s−w unos.
2. Una de las palabras guardadas de longitud l y peso w.
3. j−s unos.
4. Ceros hasta completar r.

Caben porque J+l+k/20≤r. Con B,d fijos, cada palabra se realiza en un único B+da con 0≤a<2^r, por la biyección de paridades y la imparidad del paso. Si b es el término de la palabra guardada, el de la palabra completa tiene la forma

    b_total = constante(j) + 2^(s−w) 3^(j−s) b.

Sea Y=T^r(B+da). Los N argumentos B+d(a+2^r v) con 0≤v<N dan, después de r pasos, Y+d·3^j v. En el círculo de módulo M', al multiplicar por el inverso del paso, forman N residuos consecutivos. El inicio normalizado módulo uno es

    q_j Y/M' ≡ constante'(j,B) + a/M + x_s b      (mod 1).

En efecto, se sustituye 2^r Y=3^j(B+da)+b_total y se usan los inversos **módulo M antes de dividir**. En dos palabras distintas, 1≤|Δb|≤U y |Δa|/M<1/M'≤1/D. Por (2) los inicios están separados en el círculo por más de 1/D. Así se obtienen P intervalos disjuntos de N términos **para el mismo B, el mismo d y el mismo peso total j**.

### 4. Intersecciones entre grupos de intervalos

Suponer que falla (1). Sea G el conjunto de los buenos residuos de módulo M' para el tiempo k−r+C. Tiene proporción 1/16 como en B249. Para cada peso j la unión Iⱼ de los P intervalos evita q_j G módulo M'. Su proporción es

    α=P/D ≥ 1/(6·2^16√C).

Escoger los j=s+i(C+4) con 0≤i<n=k/(20(C+4)). Tomar X uniforme módulo M'. Probar en orden inverso de j la pertenencia de 3^(j_máximo−j) X a Iⱼ. Cada suceso tiene probabilidad α. Si X pertenece a q_(j_máximo) G se evitan todos, así que la probabilidad de ausencia es al menos 1/16.

Para dos pruebas a distancia u en esta lista, q=3^((C+4)u) satisface q²≤N pues la diferencia de pesos no supera k/20 y 3²<2⁴. Sumar [la cota de los pares](CIERRE_UNIFORME.md#intervalos-vacíos-para-potencias-consecutivas) sobre los P² pares de intervalos da

    Pr(ambos) ≤ α² + 5αP/q.

Como P≤2^l y Σ_{u≥1} P·3^(−(C+4)u)≤1/2, la varianza del número de sucesos es a lo sumo 6nα. La probabilidad de ausencia es a lo sumo 6/(nα)<1/16 por la elección de k. Contradicción. Queda probada (1).

## A249 · Contraste sobre los mismos comienzos

[Control](control_separacion_cierre.py) · [Resultados](evidencia_separacion_cierre.txt)

Se prueba el tramo de separación con k=20(C+2), mucho menor que el suficiente para el último paso de la prueba. Se conservan inicio, paso y j al cambiar una palabra por todo el grupo. Un voto por grupo. Se usan los inicios 1 y 81·2^k+20, los dos pesos extremos permitidos y cinco pasos impares módulo M, incluidos una potencia positiva y una inversa de tres. Se recorren las primeras r fechas desde **cada** origen real. Los índices de la progresión son aquí parámetros aritméticos auxiliares.

| C | k | Grupos | Intervalos con una palabra | Intervalos con todas por grupo | Separación mínima en longitudes de intervalo |
|---:|---:|---:|---:|---:|---:|
| 13 | 300 | 20 | 1 | 1 | sin pareja |
| 16 | 360 | 20 | 1 | 6 | 11134 |
| 20 | 440 | 20 | 1 | 70 | 9544 |
| 24 | 520 | 20 | 1 | 924 | 2438 |

La primera cobertura está incluida en la segunda. Como fracciones del círculo son 1/D y P/D, con intersección 1/D y hueco 1−P/D. La ganancia cambia de 5/2^20 a 69/2^24 entre C=16 y C=20. El programa calcula distancias por el algoritmo de Euclides y coteja por fuerza bruta los módulos hasta 70 y las separaciones seleccionadas hasta C=16. Otra comprobación busca las aproximaciones por fracciones de denominador acotado. La tabla mide sólo la construcción de intervalos. La cota del segundo momento y la demostración de la cola son escritas.

## Dónde se pierde el factor de raíz cuadrada

Para esta vía, el segundo momento basta en cuanto nα>96 y la suma P/(3^paso−1) es a lo sumo 1/2, donde «paso» es la diferencia entre pesos totales probados. Con k de orden C quedan sólo un número acotado de pruebas espaciadas en C+4. La fracción garantizada por grupo decrece como 1/√C. Hay dos preguntas concretas.

* Al mantener B,d,j, ¿se pueden combinar varios pesos del bloque central, compensando antes o después el número de impares, y lograr proporción acotada por debajo por una constante? La separación (2) sólo se ha usado con un peso común.
* Si se conservan los grupos ya construidos, ¿se puede acotar la varianza sin sumar por separado los P² pares de intervalos? Con un paso entre pesos de orden √C y varianza de orden nα bastaría reservar un número de bits de orden C.

El umbral que falta con este método es un exceso proporcional a h. [La construcción posterior](RELOJ_SEIS_QUINTOS.md) alcanza seis quintos al admitir muchas terminaciones y obtiene un exponente inferior menor que β. En particular el coste (1+C)^(3/2) no permite tomar C=⌊h/5⌋. Incluso una cota lineal tendría que controlar su constante y el coste de proteger las visitas finales.

```sh
python3 -B control_separacion_cierre.py --excesos 13 16 20 24
```

Compilar SeparacionCierre con Lean 4.32.2 como en [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
