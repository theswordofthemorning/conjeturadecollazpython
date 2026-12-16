# Ratón, Leonas, Cigarras y Vicuñas · Cuatro pasos después de la racha

16 de diciembre de 2026 · C52, B43 y A42 · [El paso anterior](UMBRAL_TERCERO.md) · [Evidencia](evidencia_entrada_cuarto.txt)

## Qué se pregunta

Para k>0 sean x=9k+2 e y=81k+20. Usamos T(n)=n/2 para pares y (3n+1)/2 para impares positivos, continuando tras 1. Se escribe y+1=2ˢv con v impar, F=3ˢv, q=1 si F≡1 módulo 4 y q=3 si F≡3 módulo 4, G=qF. El prefijo de y tiene s pasos impares iniciales. Ponemos zᵢ=T^(s+i)(y) para i≥0.

Un visitante A es 9l+2 para 0≤l≤k o 81l+20 para 0≤l<k. Una **entrada en s+4** es Tʲ(A)=z₄ con T^(j−1)(A)≠z₃ si j>0. Puede haber una igualdad anterior a otro desfase. Al buscar la primera fecha de y alcanzada por cualquier visitante se comprueban también las fechas anteriores con el mismo límite para j. El reloj s+4 depende de la racha de y y es distinto de H+4 en [las huellas](BORDE_HUELLAS.md).

**Resultado.** El mínimo global de j es cinco. Se alcanza exactamente con s=0, k≡28 módulo 144 y A=18k+2. Fuera de k≡12 módulo 16 se necesitan al menos trece pasos. Si j≤24, al plazo H≥⌊6·max(20,⌊log₂ k⌋)/5⌋, una pareja pendiente por huellas con esta entrada tiene necesariamente apoyo en y. Todavía puede faltar el apoyo de x.

## Seis metas

Se tiene z₀=F−1 y 4z₂+1=G. Como 3 divide v y G, aplicar dos pasos desde z₂ da la tabla. Una entrada exige z₄≡2 módulo 3, pues A cumple esa congruencia y dos predecesores distintos requieren uno impar. Esto descarta G≡5 módulo 16.

| G módulo 16 | 16z₄ | j | Valor requerido de Tⁿ(A) | Condición adicional |
|---:|---:|---:|---|---|
| 1 | G−1 | n+5 | 18k+2 o 54k+8 | s=0, G=81k+21, k≡12 módulo 16 |
| 9 | 3G+5 | n+4 | 3G+5 | |
| 9 | 3G+5 | n+5 | 2G+2 | |
| 9 | 3G+5 | n+5 | 54k+14 | G=81k+21 |
| 13 | 9G+11 | n+4 | 9G+11 | |

Cada una de las seis opciones es suficiente con n≥0 y el visitante en su dominio. La tabla se obtiene retrocediendo por el otro predecesor. Ningún iterado del visitante es múltiplo de tres. De un valor 1 módulo 3 sólo se puede retroceder duplicando. Desde un valor 5 módulo 9, si se admite un predecesor impar éste es múltiplo de tres y también queda descartado.

- La fecha j=0 se excluye en la primera y última fila módulo 9. En la rama 9, (3G+5)/16 es mayor que x. Si fuese 81l+20 se requeriría 3G≡72 módulo 81. Para s=0 se tiene G=q(81k+21). Para s=1 se tiene v≡6 módulo 9. Para s≥2, 81 divide 3G. Ningún caso da el resto 72.
- En la rama 1 el otro predecesor es (G−9)/24. Debe evitar los múltiplos de tres, así que 9 no divide G. Resultan s=0, q=1 y k≡12 módulo 16. Se parte de (27k+4)/8, que vale 5 módulo 9. Dos duplicaciones dan (27k+4)/2. Este valor excede x y no puede ser 81l+20. Sus preimágenes son 27k+4 y 9k+1, ambas 1 módulo 3. Una duplicación más da las dos metas.
- En la rama 9 se retrocede dos veces por la vía par a (3G+5)/4. Se puede volver a (3G+5)/2 y luego a 3G+5. La otra posibilidad es (G+1)/2. Sus predecesores son G+1 y G/3, este último admisible sólo cuando G=81k+21. Ambos exigen otra duplicación. En la rama 13, después de dos duplicaciones se llega a un valor 5 módulo 9 y se requieren otras dos.

[CuartoRacha](CuartoRacha.lean) excluye el reloj cero y distingue los predecesores. [MetasCuarto](MetasCuarto.lean) comprueba las inversiones, incluida la imposibilidad de empezar en los sitios intermedios. [VueltaCuarto](VueltaCuarto.lean) prueba la equivalencia con la entrada al avanzar desde las metas.

## Cotas para cualquier racha

Sean M,U naturales y B>0. La inversión de [la constante dos](UMBRAL_TERCERO.md#una-cota-que-crece-con-la-racha) se extiende a

    Tᵉ(U)=3ᵉM+B  ⇒  U=LM+C,   C≥1,   3ᵉC≤BL,   3ᵉM<BU.

Se empieza con L=1 y C=B. Al invertir otro paso, la pareja pasa a (6L,2C) si el paso es par y a (2L,(2C−1)/3) si es impar. El término constante sigue siendo entero positivo. La última desigualdad se obtiene multiplicando 3ᵉ≤BL por M y usando U>LM.

Para Tⁿ(A)=c·3ˢv+B con 0<B≤2c, tomar e=min(n,s) y d=n−e. Aplicar la inversión a Tᵈ(A) con M=3^(s−e)cv da 3ˢv<2Tᵈ(A). Como A+1<2ˢv y 2ᵈ(Tᵈ(A)+1)≤3ᵈ(A+1), resulta 2ᵈ3ˢ<2·3ᵈ2ˢ. De (3/2)²>2 se sigue s≤d+1. Si n<s esto exigiría s=1 y n=0, imposible porque la meta supera A. Así **2s≤n+1**. Para las metas que dependen directamente de k se tiene s=0. En conjunto se obtiene **j≥2s+3**. [ConstanteCuarto](ConstanteCuarto.lean).

En la rama 1, j=5 exige n=0 y por tamaño A sólo puede ser 81l+20. Se descarta 54k+8 módulo 27. Para 18k+2 se necesita k≡1 módulo 9, que combinado con 12 módulo 16 da k≡28 módulo 144. La vuelta usa l=(2k−2)/9.

## Cotas por rama y ejemplos

En la rama 13 vale j≥max(25,s+23). En la rama 9 se obtiene la siguiente cota. El valor para s≥3 es una cota uniforme, sin afirmar optimalidad para cada s.

| s | q=1 | q=3 |
|---:|---:|---:|
| 0 | 13 | 21 |
| 1 | 19 | 24 |
| 2 | 23 | 23 |
| ≥3 | max(25,s+21) | max(25,s+21) |

Para s≥20 basta la cota lineal. Para cada s menor que 20 y cada q, el [árbol inverso](CONSULTA_SALIDA.md#árbol-inverso) parte de

    Cq·3ˢ·81k + Cq·3ˢ·21 + B·2ˢ = 2ˢ·Tⁿ(A).

Para (C,B)=(3,5) se excluye n≤s+18. Para (9,11) se excluye n≤max(20,s+18). Para (2,2) se excluye n hasta la cota de la tabla menos seis. Para 54k+14 se excluye n≤9. [TablaCuarto](TablaCuarto.lean) evalúa los árboles en el núcleo y [UmbralCuarto](UmbralCuarto.lean) los aplica a toda entrada. [BordeCuarto](BordeCuarto.lean) incluye el caso j=5.

[TestigosCuarto](TestigosCuarto.lean) certifica estas entradas desde A=81l+20. En particular se alcanzan los mínimos globales de las tres ramas y el valor 25 para s=4 en la rama 9. Las fechas de la tabla son entradas, sin exigir que sean las primeras coincidencias.

| G módulo 16 | s | q | j | k | l |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 5 | 28 | 6 |
| 9 | 0 | 1 | 13 | 6292 | 4419 |
| 9 | 0 | 3 | 21 | 1924910 | 1424251 |
| 9 | 1 | 1 | 19 | 414721 | 345211 |
| 9 | 1 | 3 | 24 | 4576797 | 4515195 |
| 9 | 2 | 1 | 23 | 8125055 | 6011771 |
| 9 | 2 | 3 | 23 | 9613159 | 7112827 |
| 9 | 4 | 1 | 25 | 40082443 | 29657211 |
| 13 | 2 | 1 | 25 | 11237455 | 11086203 |

## Consecuencia para los pendientes

Supongamos j≤24. La rama 1 queda [cubierta por huellas en cuatro pasos](HUELLAS_PREFIJO.md#doce-módulo-dieciséis). En las demás sólo es posible G≡9 módulo 16 con s≤2. Al sustituir en 2ˢG=q·3ˢ(81k+21) se obtienen seis opciones necesarias.

| s | Módulo de k | Resto para q=1 | Resto para q=3 |
|---:|---:|---:|---:|
| 0 | 16 | 4 | 14 |
| 1 | 32 | 1 | 29 |
| 2 | 64 | 63 | 39 |

Usar H≥⌊6·max(20,⌊log₂ k⌋)/5⌋. En una [pareja pendiente](INDUCCION_HUELLAS.md), si A es de índice menor, los dos prefijos ya dan apoyo a y, pues s+4≤6 y j≤24≤H. Si A=x hay cruce y necesariamente x carece de apoyo. Al intersectar la tabla con [las tres clases de x y su excepción](TRES_CLASES_IZQUIERDA.md) sólo sobrevive k≡63 módulo 64. Entonces s=2 y G=F.

La meta 3G+5 exigiría al menos s+23=25 pasos del visitante. La meta 54k+14 exigiría s=0. Para 2G+2 el árbol hasta n=19 deja dos ecuaciones.

    382205952k + 101187584 = 6377292A + 7534412
    764411904k + 202375168 = 19131876A + 21446116

Al sustituir A=9k+2 el lado izquierdo es mayor en ambas. [HuellaCuarto.apoyo](HuellaCuarto.lean) cierra la prueba. Para investigar un lado y todavía sin apoyo de una pareja pendiente, toda entrada por otro predecesor en s+4 necesita **j≥25**. Esto no asegura la existencia de entrada alguna.

La [sincronía de los dos lados sin apoyo](SINCRONIA_DOBLE.md#visitantes-y-cuarto-paso) extiende este resultado hasta j≤min(H,400) al exigir k≥2²⁰.

## Dos franjas al reloj fijo

Se da un voto a cada k en 2ʰ≤k<2ʰ⁺¹. La columna de entradas cuenta las ternas (k,A,j) distintas, identificando visitantes del mismo valor aunque tengan dos representaciones. El resto cuenta índices. En h=21 se conserva j≤24 para comparar con h=20. El plazo adaptativo de esa franja sería 25.

| h | Entradas | Índices con entrada | Primera en s+4 | Con entrada en 12 módulo 16 | Primera en 12 módulo 16 | Primera fuera de 12 |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 45 635 | 26 547 | 23 654 | 25 696 | 22 816 | 838 |
| 21 | 91 331 | 53 070 | 47 326 | 51 376 | 45 663 | 1663 |

[El árbol numérico](cuarto_paso.cpp) remonta directamente los dos predecesores de z₄ y excluye z₃. Repite la consulta también para cualquier fecha anterior de y, sin excluir predecesores. Para estas franjas y+1<2²⁹, s≤28 y cada paso hacia delante multiplica el valor aumentado en uno por a lo sumo 3/2. Retroceder hasta 24 veces como máximo duplica en cada paso. Los cálculos caben en 128 bits. Sólo se emiten visitantes menores que y y se usa s+4≤24, condición necesaria por las cotas anteriores.

[El control en Python](control_entrada_cuarto.py) usa las seis metas, el árbol de congruencias y la progresión de k impuesta por s y F módulo 16. De cada hoja ak+b=gA+c y cada fórmula A=el+z resulta ak≡gz+c−b módulo ge. Se resuelve la congruencia en la progresión de k y se validan directamente ambas órbitas. Para decidir las primeras fechas se visitan luego todos los prefijos ordinarios con l creciente. Al llegar a l=k se incorpora primero xₖ, se consulta yₖ y sólo entonces se incorpora yₖ. Coinciden las dos listas completas, incluidos los relojes de las anticipaciones. El [cruce agregado](cruce_cuarto_20261216.jsonl) conserva ambos condicionamientos. La exhaustividad de estos conteos es computacional.

## Reproducción

Desde esta carpeta, usar un directorio externo D en LEAN_PATH y los objetos de [la inducción por huellas](INDUCCION_HUELLAS.md#reproducción), que incluye los de [s+3](PRIMERA_TERCERO.md#reproducción).

    lean --version
    for f in CuartoRacha MetasCuarto VueltaCuarto TablaCuarto ConstanteCuarto UmbralCuarto BordeCuarto TestigosCuarto HuellaCuarto
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion cuarto_paso.cpp -o "$D/cuarto"
    "$D/cuarto" 20 > "$D/p20"
    "$D/cuarto" 21 > "$D/p21"
    python3 -B control_entrada_cuarto.py "$D/p20" "$D/p21" --cruce "$D/cruce"
    cmp "$D/cruce" cruce_cuarto_20261216.jsonl
