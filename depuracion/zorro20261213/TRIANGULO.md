# Ratón y Leonas con Cigarras · Tres reuniones y dos índices menores

16 de diciembre de 2026 · [Inducción](FALLO_MENOR.md) · [Consultas con corte](CONSULTAS_CORTAS.md) · [Lean](Triangulo.lean) · [Dos sitios altos](AltosTriangulo.lean) · [Evidencia](evidencia_triangulo.txt)

**En un conjunto de índices de densidad 997/31104, dos reuniones de índices estrictamente menores implican la reunión buscada.** Los dos sitios pueden seguir por encima de x durante cualquier plazo fijado de antemano. Se conserva el mismo parámetro en todas las ramas.

## Tres vértices

Usar T en positivos, n/2 en pares y (3n+1)/2 en impares, incluso tras 1. Con R(a)=9a+2 escribir a∼b si dos iterados de T coinciden, permitiendo fechas distintas. Es una equivalencia por determinismo. Para k≥0 poner x=9k+2, y=R(x) y Bien(k) si x∼y. La [inducción en k](FALLO_MENOR.md) puede emplear Bien(l) para l<k.

Con t entero no negativo poner i=8t+4, j=6t+3, p=9i+2, b=9j+2 y U=81t+43. Se comprueba directamente

    T²(p)=b,     R(p)=8U,     R(b)=6U+5,     T(R(b))=9U+8.

Escribir 81t+44=2ⁿv, v impar. Los dos enteros U y 9U+8 empiezan con n impares. Tras ellos se obtiene 3ⁿv−1 y 9·3ⁿv−1. Al dividir ambos por dos, las entradas resultantes tienen la misma paridad c. Tras un paso adicional quedan x e y si

    w=n+c,     4x+1=3ʷv,     4y+1=9·3ʷv.

En efecto c es el único bit con 3^(n+c)v≡1 módulo 4. Si w≥2 se obtiene x=9k+2 con 4k+1=3^(w−2)v. Los caminos son T^(n+5)(R(p))=x y T^(n+3)(R(b))=y. Así Bien(i), Bien(j) y Bien(k) unen, respectivamente, las clases de b con x, de b con y, y de x con y. Cualesquiera dos implican la tercera. No se requiere que las tres consultas se resuelvan en el mismo número de pasos.

## Qué índice disminuye

Si c=1 y n≥1, o c=0 y n≥4, se tiene 8·3ʷ≥36·2ⁿ. Basta comprobar los dos extremos y multiplicar cada vez por 3 y por 2. Por tanto 8(4x+1)≥36(81t+44), de donde x>72t+38=p, incluso en el extremo de igualdad de las potencias. Así j<i<k. Se resuelve el paso de inducción en k sin usar el corte de un doceavo.

Cuando c=0 y n es 2 o 3, el mayor es i. La condición sobre v módulo 4 fija exactamente las siguientes filas, con u≥0.

| n | t | i | j | k |
|---:|---|---|---|---|
| 2 | 16u+8 | 128u+68 | 96u+51 | 81u+43 |
| 3 | 32u+12 | 256u+100 | 192u+75 | 243u+95 |

Esta vez usar Bien(j) y Bien(k) para deducir Bien(i). Ambas orientaciones están certificadas en Lean. La exclusión afecta a un primer fallo permanente. Un vencimiento del reloj de un índice menor no es un fallo permanente.

## Densidad en los índices naturales

En la orientación j<i<k, para cada (w,c) admitido, n=w−c, la clase resultante es

    4k+1 ≡ 3^(w−2)·44·2^(−n)    módulo 3^(w+2).

El inverso de dos se toma módulo 81 en el factor que multiplica a 3^(w−2). A la inversa, dividir 4k+1 entre 3^(w−2) da v entero impar, y 2ⁿv es positivo y congruente con 44 módulo 81. Así t=(2ⁿv−44)/81 es natural, con la paridad c requerida. El valor w está fijado por ν₃(4x+1) porque 3 no divide a v. Para un mismo w las dos posibilidades de c dan residuos distintos de v módulo 3. No hay solapes. Las primeras clases son 66 módulo 81, 8 módulo 243, 650 y 416 módulo 729.

La densidad es Σ_{w≥2}3^(−w−2)+Σ_{w≥4}3^(−w−2)=1/54+1/486=5/243. La cola w>W está contenida en 3^(W−1) dividiendo 4k+1, lo que justifica pasar al límite. Las dos filas con i mayor son disjuntas y tienen densidad 3/256. Cada una es independiente de cada progresión ternaria por el teorema chino de los restos. Truncar y usar la misma cola da para la unión

    1−(1−5/243)(1−3/256)=997/31104.

Este cálculo escrito identifica familias donde basta la inducción. No estima la densidad de los que agotan un plazo.

## Ambos sitios altos

Para cada H≥0 hay k arbitrariamente grandes de la clase k=81u+66 con x+1=729u+597 divisible por 2^(H+3), porque 729 es impar. Para todo i≤H, Tⁱ(x)≥x y Tⁱ(x)≡−1 módulo 8. El segundo sitio sigue las paridades del ciclo negativo −7,−10,−5. Para verlo en positivos, a fecha j llevar a=7,10,5 en ese orden. El valor Tʲ(y)+a es divisible por 2^(H+3−j). En las tres fases, las respectivas cotas inferiores de Tʲ(y) son 9x+2, (27x+7)/2 y (27x+7)/4. Se preservan al pasar de una fase a la siguiente. Todas son ≥x y los residuos de Tʲ(y) módulo 8 pertenecen a {1,6,3}. Las dos órbitas no se encuentran ni siquiera a fechas distintas hasta H.

[Lean](AltosTriangulo.lean) prueba la existencia con cualquier cota inferior para k, ambas alturas y la separación en todo el cuadrado de relojes. Cada plazo puede requerir un origen diferente. Para el tamaño de la familia al fijar la franja véase la [comparación asintótica](ENTRADA_MENOR.md#dos-progresiones-y-el-mismo-exponente).

## Cruce sin duplicados

En 2²⁰≤k<2²¹ hay 1 048 576 orígenes. Se prueban primero los relojes de T entre 0 y 20 en cada sitio y los cortes 12(z+1)≤x. Las identidades con fechas propias se aplican después como reglas de inducción. El orden fija a qué fila se atribuye cada ganancia.

| Regla | Nuevos | Acumulado |
|---|---:|---:|
| Reunión directa | 130 276 | 130 276 |
| Dos cortes | 148 934 | 279 210 |
| 1944u+551 | 494 | 279 704 |
| 1944u+767 | 495 | 280 199 |
| k≡15 módulo 27 | 3031 | 283 230 |
| Resto de las consultas 4 y 7 | 3875 | 287 105 |
| Triángulo con k mayor | 15 826 | 302 931 |
| i≡68 módulo 128 | 3664 | 306 595 |
| i≡100 módulo 256 | 2467 | 309 062 |
| 3¹⁰ divide 4k+1 | 10 | 309 072 |

Quedan 739 504. El triángulo en sus dos orientaciones añade 21 957, entre ellos 5024 sin que ninguno alcance el corte y 228 con ambos siempre ≥x. Para k=1050069 se tiene t=103710, i=829684 y j=622263. Los sitios 9450623 y 85055609 permanecen altos hasta 20 y llegan a 20 a fechas 111 y 160. Desde 20 faltan seis pasos hasta 1. Estas fechas posteriores comprueban el testigo y quedan fuera de la regla de selección.

## Reproducción

Con las dependencias hasta [TablaMenor](FALLO_MENOR.md#reproducción) en LEAN_PATH, desde esta carpeta ejecutar

    lean --version
    lean -o "$LEAN_PATH/Triangulo.olean" Triangulo.lean
    for f in ConsultasCortas PotenciasTres AltosTriangulo EntradaMenor; do lean "$f.lean" || exit 1; done
    python3 -B control_triangulo.py --alturas 0 6 12 16 20 --potencias 12
    python3 -B control_entrada_menor.py --altura 20 --racha 12 --exceso 10 --muestras 16

El [primer control](control_triangulo.py) genera las clases por congruencia y vuelve a obtenerlas por factorización, reconstruyendo los caminos. El [segundo](control_entrada_menor.py) usa otra implementación de T, recorre todos los índices y clasifica desde x. [Resultados del segundo control](evidencia_entrada_menor.txt). Lean comprueba las implicaciones aritméticas y las familias altas. La densidad tiene prueba escrita y las cuentas de la franja son finitas.
