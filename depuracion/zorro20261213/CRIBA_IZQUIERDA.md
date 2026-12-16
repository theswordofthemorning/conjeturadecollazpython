# Ratón, Leonas, Cigarras y Vicuñas · Visitas del primer extremo en veinte pasos

16 de diciembre de 2026 · [Inducción simultánea](INDUCCION_AISLADAS.md) · [Siete clases](CribaIzquierda.lean) · [Período certificado](PeriodoIzquierda.lean) · [Restos](restos_izquierda_20261216.txt) · [Evidencia](evidencia_izquierda.txt)

**Para k positivo, x evita hasta el paso 20 todos los extremos de índices menores en exactamente 43 080 clases módulo 9 437 184.** La proporción exacta es 1795/393216, alrededor de 0,4565 %. En la franja de h=20 quedan 4789 candidatos. Es una condición necesaria para carecer de contacto con cualquier prefijo anterior a plazos H≥20.

## Mapa y relojes

Para positivos, T lleva los pares a n/2 y los impares a (3n+1)/2. Se continúa al pasar por 1. Para cada k≥1 se fijan x=9k+2 e y=81k+20. Una **visita directa de x** hasta H significa

    Tⁱ(x) ∈ {9l+2, 81l+20} para algún 0≤l<k y algún 0≤i≤H.

Se fija en cero el reloj del extremo anterior. El [contacto del grafo](FECHAS_GRAFO.md#población-y-relojes) admite en ese extremo cualquier fecha entre cero y H. Así, si no hay contacto en H≥20, tampoco hay visita directa hasta 20. La recíproca puede fallar. En los [cinco retrasos](CINCO_CONTACTOS.md#dos-coincidencias-y-un-corte) se ven las dos clases de coincidencia.

## Criterio exacto

Sea R la lista de [5385 restos binarios](restos_izquierda_20261216.txt). Para todo k≥1 se tiene

    No hay visita directa hasta 20  ↔  k mod 9 ≠ 2  y  k mod 2²⁰ ∈ R.

En la fecha cero x sólo puede ser el segundo extremo de una pareja menor. La igualdad 9k+2=81l+20 equivale a k=9l+2. Esto da la primera exclusión.

Para i≥1 y k=r+2ⁱt, 0≤r<2ⁱ, la [traslación](../raton20261212/TresUnos.lean) da

    Tⁱ(x) = a t + b,    b = Tⁱ(9r+2),    a = 9·3ʷ,

donde w cuenta entradas impares en las i aplicaciones que empiezan en 9r+2. Al cambiar t se conserva la paridad de cada entrada hasta la última de esas i aplicaciones. Para cada resto se comprueba una de estas dos posibilidades.

1. **Visita para todos los levantamientos positivos.** Para (m,c) igual a (9,2) o (81,20) se tiene a=mu, b=mv+c, u≤2ⁱ y v<r. Se admite además v=r=0 si u<2ⁱ, pues en ese caso t≥1. Así l=ut+v<k.
2. **Ningún levantamiento visita en esta fecha.** Basta que b no sea 2 módulo 9, pues a es múltiplo de 9. También basta que a≥9·2ⁱ y b≥9r+2, y que se cumpla una de las dos condiciones siguientes para el segundo extremo. O bien el coeficiente a es múltiplo de 81 y b no es 20 módulo 81, o bien a≥81·2ⁱ y b≥81r+20. En el primer caso falla la congruencia y en el segundo se está fuera del rango.

Se empieza con r=0,1 en i=1. En el primer caso se termina la rama. En el segundo se prueban r y r+2ⁱ en el nivel siguiente. La [comprobación de uniformidad](ExactaIzquierda.lean) certifica que estas alternativas bastan en todas las ramas hasta i=20. La [equivalencia](VisitaIzquierda.lean) usa esa comprobación en el sentido necesario y las identidades afines en el suficiente. Hacen falta ambas direcciones. Sólo exhibir visitas válidas en algunas ramas daría una cota superior para las restantes.

Quedan 5385 restos en el nivel 20. [El recuento](ContarIzquierda.lean) y [la lista](RestosIzquierda.lean) verifican en el núcleo la longitud, la ausencia de duplicados y la equivalencia con carecer de cualquier marca de visita positiva. Cada resto r tiene nueve levantamientos r+2²⁰j, 0≤j<9, módulo 9·2²⁰. Como 2²⁰ es primo con 9 se excluye exactamente uno. [PeriodoIzquierda.periodo](PeriodoIzquierda.lean) prueba la equivalencia para todo k positivo y los 43 080 restos distintos. Se da un período suficiente. No se ha determinado aquí el mínimo.

## Las siete clases

Antes de construir la lista completa se puede detener la partición en siete clases. De 111 hojas, 66 encuentran un primer extremo anterior, 38 un segundo y siete requieren más estudio. En la tabla, para k=2ⁱt+r, la columna del iterado da Tⁱ(x). La columna R cuenta los residuos de la lista binaria que pertenecen a la clase.

| i | r | Tⁱ(x) | R | Sin visita a 20 en h=20 | Pendientes de S sin apoyo x | Sin apoyo en ambos |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 21 | 6561t+2186 | 4013 | 3566 | 685 | 199 |
| 9 | 303 | 59049t+34991 | 969 | 862 | 161 | 39 |
| 11 | 682 | 177147t+59048 | 141 | 125 | 0 | 0 |
| 14 | 4247 | 1594323t+413342 | 20 | 18 | 0 | 0 |
| 17 | 131070 | 14348907t+14348906 | 5 | 5 | 0 | 0 |
| 19 | 233015 | 43046721t+19131875 | 2 | 1 | 0 | 0 |
| 6 | 63 | 729t+722 | 235 | 212 | 34 | 10 |
| | Total | | 5385 | 4789 | 880 | 248 |

En las seis primeras filas, comparar ambas pendientes y ambos términos independientes con y=81·2ⁱt+81r+20 da Tⁱ(x)>y. Se certifica la desigualdad para toda la clase, aun en los k con alguna visita. En la séptima fila, k=64t+63 y n=81t+80 dan

    T⁶(x)=9n+2,    T⁶(y)=27n+2.

Por tanto Bien(k) equivale a la reunión de los primeros extremos de n y 3n. [Lean](SieteIzquierda.lean) certifica las desigualdades y la equivalencia. Como n>k, la transformación por sí sola no permite invocar la inducción en índices menores.

Las tres últimas columnas son conteos en 2²⁰≤k<2²¹ con un voto por k. En las dos últimas se mantiene fija la [regla simultánea S](INDUCCION_AISLADAS.md#comparación-por-índice) a plazo 24. De los 880 pendientes sin apoyo en x, 632 tienen apoyo en y y 248 tampoco lo tienen en y. Las cuatro filas intermedias siguen en la clasificación universal. Los ceros se refieren a esta franja. Al admitir [visitantes de fecha positiva](VISITANTE_TRES.md), la [clasificación al plazo de 6h/5](TRES_CLASES_IZQUIERDA.md) deja en las cuatro filas intermedias un único índice sin contacto izquierdo para h≥20. El [cruce por fecha](cruce_izquierda_20261216.jsonl) conserva los mismos 880 al variar el plazo de la visita de cero a veinte.

## Aplicación a las raíces

Sea 4≤A<B y H(k) no decreciente, con H(k)≥20 en A≤k<B. Por la [inyección](INDUCCION_AISLADAS.md#una-raíz-distinta-por-ganancia), cada caso que gana S frente al grafo exige una raíz l distinta con l<k≤12l+3. Resulta l≥1 y sus dos lados carecen de contacto con todo índice menor que l hasta H(k). Por el criterio exacto,

    #ganancias ≤ #{ l < B con A≤12l+3, l mod 9 ≠ 2 y l mod 2²⁰ ∈ R }.

Esta deducción escrita combina la inyección y el criterio formalizados. Se admite que l<A. Contar sólo los 4789 de la franja de h=20 podría omitir raíces. Aplicado a los propios índices k, el filtro descarta candidatos al fallo de apoyo del primer extremo. No resuelve la falta de apoyo sólo en y, que es la parte más numerosa.

## Reproducción

Con D incluido en LEAN_PATH y los [objetos hasta CruceAisladas](INDUCCION_AISLADAS.md#controles-y-reproducción) preparados, desde esta carpeta ejecutar

    lean --version
    for f in CribaIzquierda ExactaIzquierda VisitaIzquierda ContarIzquierda RestosIzquierda PeriodoIzquierda SieteIzquierda
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B criba_izquierda.py --generar "$D/restos.txt"
    cmp "$D/restos.txt" restos_izquierda_20261216.txt
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic visitas_izquierda.cpp -o "$D/visitas"
    "$D/visitas" "$D/restos.txt" "$D/fechas.txt"
    python3 -B criba_izquierda.py --cotejar "$D/restos.txt" "$D/fechas.txt" "$D/a20.txt" "$D/cruce.jsonl"
    cmp "$D/cruce.jsonl" cruce_izquierda_20261216.jsonl

El archivo a20.txt se obtiene con el programa aisladas de la ficha anterior. [Python](criba_izquierda.py) construye los coeficientes por paridad y contrasta cada fila del cruce. [C++](visitas_izquierda.cpp) recorre directamente k=1,…,9 437 184 y busca cada visita usando sólo T, restos y tamaños. Esto incluye el extremo positivo de la clase cero. Las [huellas y los axiomas](evidencia_izquierda.txt) separan las cuentas y los teoremas. El archivo de texto de los restos se contrasta por ejecución independiente. Lean verifica su propia lista interna.
