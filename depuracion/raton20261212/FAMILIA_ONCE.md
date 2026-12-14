# Una familia basta para los siete candidatos

[Mapa de 96 filas](MAPA_FAMILIAS.md) · [Traslado de los siete](OCHO_RELOJES.md) · [Siete candidatos](SIETE_RELOJES.md) · [Bandas anteriores](BANDA_INTERNA.md) · [Equivalencias en Lean](FamiliaOnce.lean) · [Reproducción](#reproducción)

## Resultado

En los enteros positivos usamos T(n)=n/2 en los pares y T(n)=(3n+1)/2 en los impares. Escribimos a∼b si Tⁱ(a)=Tʲ(b) para enteros i,j≥0 independientes. Sea R(x)=9x+2. Un **acierto** en x es la existencia de algún d entre 1 y 7 con x∼Rᵈ(x).

> **Collatz equivale a que haya un acierto en cada 15k+11, k≥0.**

La familia queda cerrada bajo R porque R(15k+11)=15(9k+6)+11. La petición cubre una de cada quince entradas positivas. Para cada entrada se puede elegir un d distinto. La equivalencia deja abierta la existencia universal de esas reuniones.

La [prueba de fuego de los imitadores](FUEGO_ONCE.md) excluye un plazo fijo para los siete saltos, incluso con relojes independientes. En la fase −7 hay que dejar crecer también el margen después de la imitación.

Hay tres pruebas independientes de suficiencia en el sentido de que cada fila de la tabla usa sólo los aciertos de su propia columna de restos. Comparten las reglas de Collatz, la construcción de los bloques y el verificador. En particular, la fila de 2 y 5 resuelve el [cruce entre 11 y 14](BANDA_INTERNA.md#dos-maneras-de-quitar-familias).

| c | Restos permitidos de x módulo 15 | Índices de H módulo 5 | Clases de descenso | Aristas | Máximo por camino |
|---|---|---|---:|---:|---:|
| 0 | 11 | 0 | 100 | 703 | 65 |
| 1 | 8, 14 | 1, 4 | 68 | 262 | 29 |
| 2 | 2, 5 | 2, 3 | 85 | 374 | 39 |

Un fallo de Collatz obligaría a que **los tres grupos disjuntos contengan fallos de los siete saltos**. Más abajo se demuestra que, en ese caso, hay infinitos en cada grupo.

Una [segunda equivalencia en 27k+20](FAMILIA_VEINTE.md) parte de otro conjunto de índices de H y conecta con la familia P original.

## De las reuniones al descenso

Sea g(n) la identidad de 2n−1, es decir, su clase para ∼. Escribimos H(a) para g(a)=g(2a). Se usan las tres identidades incondicionales de [Banda](Banda.lean)

    g(2a)=g(3a),   g(4a−1)=g(a),   g(4a+1)=g(3a+1).

En las dos primeras a≥1 y en la tercera a≥0. Se pueden recorrer en ambos sentidos. Cuando H(a) está disponible se puede pasar también de a a 2a o a 3a y volver. Las aristas unen **índices con la misma identidad**. Sus cantidades en la tabla no miden el tiempo hasta una reunión física.

**Paso 1.** Fijar una sola fila y suponer los aciertos de esa fila. Para a de su columna de índices escribir a=2ᵗu con u impar y m=3ᵗu. Se tiene H(a) si y sólo si H(m) por g(2a)=g(3a) aplicada repetidas veces a ambos extremos. Al cambiar 2 por 3 se cambia de signo módulo 5. Por tanto m pertenece al mismo grupo.

Si m≡1 módulo 4, H(m) vale por la pareja de dos pasos. Si m≡3 módulo 4, usar

    xᵢ=(9ⁱ·3m−1)/4,    i≥0.

Se cumple xᵢ≡2 módulo 3. Dado que 9≡−1 módulo 5, todos los xᵢ están en la columna de restos de la fila. Los [bloques de siete](BANDA_INTERNA.md#pasar-de-h-a-los-siete-candidatos) y la propagación hacia atrás dan H(m). Basta pedir los aciertos para 0≤i<2^74. El límite sólo acota posiciones en esa sucesión. No hay límite impuesto a los relojes de T.

**Paso 2.** Para cada índice n>1 se busca cualquier y positivo estrictamente menor con g(n)=g(y). En este paso los índices intermedios pueden crecer. La [tabla de descenso](evidencia_descenso_ramas.txt) cubre cada fila completa, empezando en n=60v+r, 1≤r≤60, v≥0. Si hace falta se subdivide v en pares e impares. Cada nodo de un camino es de la forma av+b. El verificador comprueba la identidad de cada arista para todos los v. Si se invoca H, el coeficiente de v es múltiplo de cinco y el término independiente pertenece al grupo permitido.

Para el último nodo dv+e se verifican 1≤e, d≤a y e<b respecto del primero av+b. Se admite también e=b=1 con d<a porque en ese caso n>1 implica v>0. La inducción fuerte concluye g(n)=g(1) para todo n≥1. Esto cubre los impares y los pares se reducen por divisiones. La implicación inversa vale porque, si todos llegan a 1, se puede tomar d=1 siempre.

[Verificador de aristas, familias y descenso](DescensoRamas.lean) · [Generador](descenso_ramas.py) · [Teoremas once, dos_cinco y ocho_catorce](FamiliaOnce.lean)

## Una V que se puede transportar

Para la fila 11, el camino de n=60v+32 llega a y=45v+24. En términos de los impares conecta 120v+63 con 90v+47. Esta es su lista de índices.

    60v+32, 240v+127, 320v+169, 1280v+675, 3840v+2025,
    2880v+1519, 720v+380, 360v+190, 180v+95, 45v+24.

Hay una forma de verlo directamente. Poner A=960v+506 y D=135v+71. Ambos tienen resto 11 módulo 15. Se verifican sin hipótesis

    T(120v+63) = T⁴(A) = 180v+95,
    T(90v+47) = D,
    T⁶(R(A)) = R(D).

Si A∼R(A) y D∼R(D), queda unida la pareja original. Además, en v=4u+1 hay una segunda V incondicional.

| Inicio | Reloj de T | Sitio común |
|---|---:|---|
| A=3840u+1466 | 8 | 405u+155 |
| D=540u+206 | 2 | 405u+155 |
| R(A)=34560u+13196 | 6 | 4860u+1856 |
| R(D)=4860u+1856 | 0 | 4860u+1856 |

Así, A∼R(A) **si y sólo si** D∼R(D), con D<A. El transporte es para el primer candidato. La tabla por sí sola no asegura que exista ese encuentro. Como control adicional, en v=32u se tiene T⁸(3840u+63)=T⁶(2880u+47)=10935u+182 sin hipótesis. [Fórmulas en Lean](ParOnce.lean) · [Control entero](control_par_once.py).

## Si falla uno, falla otro mayor en el mismo grupo

Fijar c como en la primera tabla. Para m impar de ese grupo, el fallo de H(m) exige m≡3 módulo 4. Construimos una segunda tabla, esta vez desde m hasta 2m. Cada paso condicional H(a) se lleva hasta un impar q cambiando de 2 a 3 todos los factores dos de a. El verificador exige q del mismo grupo y

    m < q ≤ 576m.

Si todos esos H(q) fueran ciertos, la cadena probaría H(m). Por contraposición, un fallo impar produce otro fallo impar mayor de su propio grupo. La cobertura se obtiene subdividiendo las clases m≡3 módulo 4 según el resto módulo 5 y módulo 3, y luego por paridad del parámetro.

| c | Clases de propagación | Aristas | Máximo por camino |
|---|---:|---:|---:|
| 0 | 41 | 1730 | 117 |
| 1 | 18 | 719 | 103 |
| 2 | 15 | 546 | 62 |

[Tabla](evidencia_propaga_ramas.txt) · [Generador](propaga_ramas.py) · [Verificador del intervalo](PropagaRamas.lean) · [Implicaciones en Lean](FallosRamas.lean)

**Primer candidato.** Para x del grupo y 3m=4x+1, H(m) equivale exactamente a x∼R(x). En efecto, 2m−1 llega a 4x en un paso y 4m−1 llega a 9m−1 en dos. La pareja de dos pasos reúne este último con 27m−1=4R(x). Desde ambos múltiplos de cuatro se divide dos veces. Por tanto, si x no se reúne con R(x), existe otro fallo del primer candidato en y del mismo grupo con

    x < y,    4y+1 ≤ 576·(4x+1).

**Siete candidatos.** Si x falla los siete, en particular falla el primero. Se obtiene entonces un z>x que falla el primero con la cota anterior. Si todos los Rⁱ(z) para 0≤i<2^74 acertaran, la reunión se propagaría hacia atrás hasta z∼R(z). Por ello hay un y=Rⁱ(z) que falla los siete. Para B=9^(2^74) se tiene

    x < y,    4y+1 ≤ 576·B·(4x+1).

Lean verifica la desigualdad para cualquier B que acote las potencias necesarias. La cota explícita es enorme. Se sigue por iteración que un contraejemplo a Collatz obligaría a infinitos fallos de los siete en cada grupo, con crecimiento a lo sumo geométrico de una sucesión de fallos. Esta última lectura por iteración es una consecuencia escrita. Los certificados no construyen un fallo real.

## Reproducción

Desde esta carpeta ejecutar `sh comprobar_ramas.sh`. El [guion](comprobar_ramas.sh) rehace las tablas y coteja las evidencias antes de compilar en un directorio temporal vacío, con Lean 4.32.2 sin Mathlib. Python busca caminos y verifica por aritmética entera las coberturas periódicas. Como control separado evalúa las aristas en ocho parámetros desde 0 hasta 2^80. El control de las dos parejas usa 4098 índices.

La prueba universal de los caminos usa las tablas generadas y un verificador demostrado en Lean. El núcleo evalúa las condiciones mediante `decide +kernel`. Cada tabla se acepta sólo tras probar la cobertura de todas sus clases, incluidas las subdivisiones y los extremos del descenso. Los `#print axioms` muestran a lo sumo propext, Classical.choice y Quot.sound. La estrategia de búsqueda y sus topes sólo sirven para encontrar las listas.

Queda por demostrar una reunión para cada miembro de una fila. Un siguiente ensayo es clasificar los descensos simultáneos de x y de R(x) hacia una pareja menor de la misma fila, como en la V de 1466 y 206, y determinar qué índices quedan fuera.
