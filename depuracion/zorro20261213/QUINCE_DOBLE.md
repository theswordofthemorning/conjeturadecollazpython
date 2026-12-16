# Ratón, Leonas, Cigarras y Vicuñas · Mínimo de quince para dos lados sin apoyo

16 de diciembre de 2026 · C54, B45 y A44 · [Sincronía](SINCRONIA_DOBLE.md) · [Evidencia](evidencia_quince_doble.txt)

## Mínimo global y primer índice

En enteros positivos, T(n)=n/2 si n es par y (3n+1)/2 si es impar. Se continúa tras 1. Para k≥2²⁰ sean x=9k+2, y=81k+20, h=⌊log₂ k⌋ y H=⌊6h/5⌋. Los visitantes usan el mismo plazo H que la pareja examinada. Un doble es una pareja donde cada lado carece de [apoyo por huellas](INDUCCION_HUELLAS.md). Se consideran reuniones directas Tⁱ(x)=Tʲ(y) con ambos relojes desde cero hasta min(H,400).

**La fecha común mínima entre todos los dobles con reunión directa es 15. El primer índice que alcanza esa fecha es 12 253 269.** En esa pareja h=23 y H=27. La reunión transmite cualquier llegada a 1 entre ambos lados. Por sí sola deja abierta la salida hacia un índice menor.

El límite inferior y la clase necesaria se prueban en Lean. Para la existencia y el primer índice, Lean verifica la igualdad de las órbitas y la deducción bajo una hipótesis finita. Los cálculos sobre huellas que verifican esta hipótesis son externos al núcleo.

## Dos fechas y tres clases

En esta sección también vale cualquier H mayor que el plazo adaptativo. La [sincronía](SINCRONIA_DOBLE.md#separación-de-potencias) da i=j y dos pasos impares más desde x. Una igualdad a fecha común ≤n persiste en n. Para n=14 o 15, la diferencia de pesos en n permite [proyectar](SINCRONIA_DOBLE.md#traslaciones-y-fecha-trece) la igualdad al representante b=k módulo 2ⁿ. En efecto, al escribir k=b+2ⁿt se restan a las imágenes dos cantidades iguales, 9·3ᵖt y 81·3ᵖ⁻²t, donde p cuenta los pasos impares desde x.

El [filtro izquierdo](TRES_CLASES_IZQUIERDA.md) exige k≡21 o 63 módulo 64, k≡303 módulo 512 o k=39 768 215. El índice excepcional falla la igualdad en ambas fechas al proyectar. El [control directo](control_quince_doble.py) itera desde ambos lados de cada representante b, incluido cero. Se cuenta la igualdad en n aunque se haya producido antes.

| n | Representantes | En las tres clases | Igualdad en n | Ambas condiciones |
|---:|---:|---:|---:|---:|
| 14 | 16 384 | 544 | 1533 | 17 |
| 15 | 32 768 | 1088 | 3260 | 47 |

Para un doble tampoco se puede activar el [filtro de visitantes de hasta tres pasos](VISITANTE_TRES.md) en los primeros veinte niveles. Denotemos por Sⱼ el valor de `FiltroTres.siempre j (k % 2^j)`. Dos tablas comprobadas mediante `decide +kernel` dentro de las tres clases dan las implicaciones siguientes.

- [CatorceDoble.tabla](CatorceDoble.lean). La igualdad proyectada en 14 exige S₁₄, S₈ o k≡2133 módulo 16 384.
- [QuinceDoble.tabla](QuinceDoble.lean). En 15 exige S₁₅, S₁₄, S₈, k≡2133 módulo 16 384 o k≡1839 o 30 805 módulo 32 768.

Quedan dos exclusiones que usan el lado derecho. Una vez demostradas, `CatorceDoble.tarde` descarta toda reunión en los primeros catorce pasos y `QuinceDoble.unica` obliga a k≡30 805 módulo 32 768 para una reunión en quince.

## Dos caminos hacia índices menores

Para a+1=2ʳv con v impar, tomar F(a)=3ʳv. De las [reglas de la huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) usamos las siguientes, escritas en orden de aplicación. El plazo H sólo limita la fecha desde la que se inicia un camino.

| Paso | Condición | Destino |
|---|---|---|
| P | a par | a/2 |
| D | a>1, a≡1 módulo 4 | (3a+1)/4 |
| V | a>1 impar, F(a)≡1 módulo 4 | ⌊a/2⌋ |
| U | F(a)≡3 módulo 4 | 2a+1, operación final |

**[k=16 384t+2133](VecinaCatorce.lean), H≥3.** Para todo t≥0, desde T³(y)=1 492 992t+194 393 se aplica D,V,D,D hasta a=16w+13, con w=19 683t+2562. En el paso V se parte de 1 119 744t+145 795, cuyo F es 9(279 936t+36 449)≡1 módulo 4.

Se cumple F(4w+3)=F(6w+5)=9F(w) al factorizar 4(w+1) y 6(w+1). Como F(w) es impar, hay dos casos.

- Si F(w)≡1 módulo 4, desde a se aplica D,P,V. Se pasa por 12w+10 y 6w+5 hasta llegar a 3w+2=xₗ con l=6561t+854.
- Si F(w)≡3 módulo 4, se tiene F(a)=3(8w+7)≡1 módulo 4. Desde a se aplica V,P,U. Se pasa por 8w+6 y 4w+3 hasta llegar a 8w+7=T(yₗ) con l=3888t+506.

En ambos casos l<k y el contacto da apoyo en y.

**[k=32 768t+1839](VecinaQuince.lean), H≥1.** Desde T(y)=3 981 312t+223 469 se aplica D,P,D,V,D,D,D,P hasta z=118 098t+6629. El paso V parte de 1 119 744t+62 851 con F=9(279 936t+15 713)≡1 módulo 4. Como 3 no divide a z y 2(z+1)≤x, el [corte por un único valor](HUELLAS_PREFIJO.md#corte-por-un-único-valor) da un punto de la huella b≡2 módulo 9 con b≤2z+1<x. Así b=xₗ con l<k.

## La progresión restante

En k=30 805+32 768a, con a≥0, los destinos se calculan en a=0 y se trasladan usando los pesos 10 y 8. Se obtiene

    T¹⁵(x) = T¹⁵(y) = 499 610 + 531 441a.

En la fecha 14 las imágenes son 999 220+1 062 882a y 333 073+354 294a. La primera es par y la segunda impar. Por tanto la primera igualdad de relojes iguales se da en 15 para toda la progresión. El apoyo requiere una comprobación distinta.

Para k≥2²⁰ se tiene a≥32. La [formalización del testigo](TestigoQuince.lean) verifica la fecha, el plazo y los pesos en a=373 y separa como `Comprobacion` dos hechos finitos. Con ellos demuestra que se alcanza el mínimo y que ningún índice menor del dominio lo alcanza.

| a | k | h | H | x | y | T¹⁴(x) | T¹⁴(y) | Imagen común en 15 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 373 | 12 253 269 | 23 | 27 | 110 279 423 | 992 514 809 | 397 454 206 | 132 484 735 | 198 727 103 |

### Ausencia de apoyo para a=373

Las dos huellas tienen 81 y 79 elementos. Su intersección tiene 53 y su unión 107, con mínimo 73 519 615. Para cada l desde 0 hasta k−1 se cruza la unión de las huellas de xₗ e yₗ al mismo H=27 con cada una de las dos huellas del testigo. Los 12 253 269 índices quedan en la categoría «ninguna».

[El programa en C++](contraste_quince.cpp) compara dos recorridos. El primero construye las huellas completas con [Rutas](huellas.cpp). El segundo recorre cada rama recursivamente y descarta el subárbol de z si 2z+1 es menor que el mínimo buscado. Todas las bajadas decrecen y una operación final produce a lo sumo 2z+1. Ambos recorridos usan el mismo filtro de pertenencia por 16 bits bajos, seguido de comparación con el entero completo. Las cotas k<2²⁷ y H≤31 permiten usar enteros sin signo de 64 bits. Para un valor z del prefijo, z+1≤(3/2)³¹(81k+21), y aun el triple de esa cota es menor que 2⁶⁴.

### Apoyo para 32≤a<373

Basta exhibir un contacto en uno de los dos lados. Cada fila de los [341 certificados](testigos_quince_20261216.txt) contiene k, H, lado de k, índice menor l, lado de l, fecha j y punto b. Cero designa x, uno designa y. El plazo es el propio de k en cada fila.

El generador expande ambos prefijos con [ampliar](contraste_huellas.py). Desde cada b de su unión busca visitantes por preimágenes 2b y, si b≡2 módulo 3, (2b−1)/3. El verificador reconstruye la huella indicada por recursión, comprueba l<k y 0≤j≤H e itera el visitante hacia delante hasta b. Los certificados usan 334 veces la fecha cero, dos veces la 2, dos veces la 3 y una vez cada una de las fechas 4, 6 y 27. La prueba usa sólo la validez de los testigos, sin requerir que la búsqueda inversa sea exhaustiva.

## Reproducción

Desde esta carpeta, con D externo en LEAN_PATH y los objetos previos de [sincronía](SINCRONIA_DOBLE.md#reproducción), ejecutar

    lean --version
    for f in VecinaCatorce CatorceDoble VecinaQuince QuinceDoble TestigoQuince
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -fopenmp contraste_quince.cpp -o "$D/contraste_quince"
    python3 -B control_quince_doble.py "$D/contraste_quince" testigos_quince_20261216.txt cruce_quince_doble_20261216.jsonl --hilos 5

Para regenerar los certificados y las [tres filas agregadas](cruce_quince_doble_20261216.jsonl) en archivos aparte, usar

    python3 -B control_quince_doble.py "$D/contraste_quince" "$D/testigos" "$D/cruce" --hilos 5 --generar
    cmp "$D/testigos" testigos_quince_20261216.txt
    cmp "$D/cruce" cruce_quince_doble_20261216.jsonl

El control compara además 60 casos de borde con Python y exige el rechazo de seis entradas inválidas. La [evidencia](evidencia_quince_doble.txt) guarda versiones, axiomas y sumas SHA-256. Los [levantamientos del primer testigo](LEVANTAMIENTO_QUINCE.md) dan una primera exclusión uniforme. Queda por caracterizar todos los a que conservan ambos lados sin apoyo al plazo adaptativo.
