# Ratón, Leonas, Cigarras y Vicuñas · Inducción simultánea sobre las parejas aisladas

16 de diciembre de 2026 · [Inyección](InyeccionRaices.lean) · [Reducción](InduccionAisladas.lean) · [Comparación](CruceAisladas.lean) · [Cruces](cruce_aisladas_20261216.jsonl) · [Evidencia](evidencia_aisladas.txt)

**La inducción que exige la llegada a 1 de ambos extremos de cada pareja permite aprovechar cualquier contacto anterior.** A plazo 24 en h=20 cubre 120 casos que el grafo dejaba abiertos. Añade una obligación en diez casos donde los dos extremos se reúnen sin llegar al corte ni tener contacto con un índice menor. El balance deja 108 404 pendientes en la nueva inducción. Los pasos certificados siguen siendo condicionales.

## Qué hace falta probar

En los positivos, T divide por dos los pares y lleva n impar a (3n+1)/2. Se continúa tras 1. Sean k≥0, x=9k+2 e y=81k+20. Bien(k) pide un iterado común con relojes independientes, sin tope. Ambos(k) pide que tanto x como y lleguen a 1. Para un plazo natural H por extremo se escribe P(a)={Tⁱ(a) con 0≤i≤H}.

* Un **contacto** de a es una intersección de P(a) con algún prefijo de un extremo de índice m<k. En particular, las fechas del visitante y del visitado pueden diferir.
* Un **apoyo** de a es un contacto o la presencia en P(a) de un z>0 con 12(z+1)≤x.
* Hay **reunión directa** cuando P(x) y P(y) se intersectan.
* Una **salida** de la pareja significa que uno de sus lados tiene apoyo a algún plazo finito J, posiblemente mayor. Se admite también la base k=0, cuyo primer extremo es 2.

**Reducción.** Elegir cualquier función H(k) con valores naturales. Collatz equivale a verificar estas dos obligaciones para cada k, examinando los apoyos y la reunión directa al plazo elegido.

1. Si falta al menos un apoyo y no hay reunión directa, probar Bien(k).
2. Si faltan ambos apoyos, probar una salida, incluso cuando los extremos ya se han reunido.

La primera obligación admite cualquier prueba de reunión. En la segunda basta encontrar un solo extremo que alcance el corte o toque alguna pareja anterior. La fecha J es libre. Una pareja sin apoyos ni reunión debe satisfacer las dos obligaciones.

**Demostración.** Suponer Ambos(m) para cada m<k. En particular vale Bien(m), de modo que la [base de 87 hojas](FALLO_MENOR.md#de-dónde-sale-el-doce) certifica la llegada a 1 desde cualquier sitio bajo el corte. Un contacto también da llegada a 1 al heredarla del extremo anterior. Así, con dos apoyos se obtiene Ambos(k). Con uno basta la reunión directa o la primera obligación para transferir la llegada al otro lado. Sin apoyos aún se obtiene Bien(k) por la reunión directa o por la primera obligación. La segunda da la llegada de uno de los extremos y se vuelve a transferir al otro. Para k=0 se usa T(2)=1 y T⁵(20)=2.

Por inducción fuerte se obtiene Ambos(k) para todo k. De ahí se deduce Bien(k) para cada k y se aplica [el cierre por cortes](FALLO_MENOR.md). En sentido inverso, si todos llegan a 1, siempre hay reunión. Para k>0 se encuentra el primer extremo de la pareja de índice cero en el valor 1, en su paso uno. [Lean](InduccionAisladas.lean) verifica la equivalencia y el paso individual. La validez de la reducción admite plazos que disminuyen.

## Comparación de las dos inducciones

Llamemos G al éxito del [grafo anterior](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones), que certifica Bien(k) bajo Bien(m) para m<k. Llamemos S a tener dos apoyos o una reunión directa con al menos un apoyo. Esto certifica Ambos(k) bajo Ambos(m) para m<k. Las palabras ganancia y coste se refieren al cambio de criterio a igual plazo y sobre los mismos k. Cambian la hipótesis y la conclusión.

| Resultado | Caracterización exacta |
|---|---|
| S sin G | G falla y cada lado tiene contacto o su componente contiene un corte. |
| G sin S | Hay reunión directa y faltan los dos apoyos. |

Si un lado carece de apoyo y tampoco hay reunión directa, su prefijo está aislado del resto. La pertenencia se conserva a lo largo de cada arista. Su componente no tiene corte y G falla. En particular, cuando G falla, un lado que tiene corte en su componente pero carece de contacto debe tener corte en su propio prefijo. Si hay reunión directa, G vale y S sólo puede fallar cuando los dos lados carecen de apoyo. Esto prueba ambas filas. [Lean](CruceAisladas.lean) comprueba las equivalencias y la suficiencia de S.

## Una raíz distinta por ganancia

En el grafo de k, llamar raíz al menor índice l<k de una componente sin corte que contiene una consulta anterior. La arista de l coloca sus dos extremos en esa componente. Por minimalidad ninguno tiene contacto con un índice anterior a l. Todos los sitios de sus dos prefijos superan el corte de k. En particular 12(9l+3)>9k+2, de donde k≤12l+3. Es la condición del [índice mínimo](FECHAS_GRAFO.md#el-índice-mínimo-de-una-componente).

Ante una ganancia las componentes de x e y son distintas y al menos una carece de corte. Cada componente sin corte contiene una consulta anterior por la primera fila de la tabla. Se elige una raíz según dos casos.

* Si hay una sola componente sin corte, tomar su raíz l. Al incorporar la arista de k para las consultas futuras, esa raíz se conecta al corte de la otra componente.
* Si ambas carecen de corte, sus raíces son distintas. Tomar la mayor. Al incorporar la arista de k queda conectada a la menor.

Para K>k y J≥H, todas las aristas utilizadas siguen en el grafo y el corte sólo se hace más permisivo. Por tanto l ya no puede ser raíz de una componente sin corte. [Lean](InyeccionRaices.lean) formaliza la elección, la pérdida permanente de la condición de raíz y la inyección para **cualquier H(k) no decreciente**.

### Balance inicial por inyección y sustracción

Sea I el conjunto de índices sin ningún apoyo a su propio plazo y D el de reuniones directas. En un intervalo inicial 0≤k<N, la imagen de las ganancias está en I. En efecto, l<k<N y H(l)≤H(k), y el corte de l es más exigente. Las pérdidas son exactamente I∩D. Restando ambos recuentos se obtiene

    #S − #G ≤ #I − #(I∩D) = #(I fuera de D).

Es una consecuencia escrita de los dos teoremas. Para A≤k<B, la imagen puede incluir l<A. Hay que admitir al menos el rango 0≤l<B con A≤12l+3 al acotar las posibles raíces. En particular, la cota para intervalos iniciales no se aplica directamente a los 238 casos de la franja de h=20. Una raíz puede ser ella misma una pareja que se reúne directamente.

## Comparación por índice

Un voto por k de 2ʰ≤k<2^(h+1). Se cruzan G y S en la [misma población](cruce_aisladas_20261216.jsonl), sin promediar sobre trayectorias ni clases. Se usan los plazos iniciales del [cruce de fechas](FECHAS_GRAFO.md).

| h | H | Total | G y S | Sólo G | Sólo S | Ninguno | Pendientes de S |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 4 096 | 2 566 | 0 | 4 | 1 526 | 1 526 |
| 16 | 16 | 65 536 | 51 279 | 3 | 32 | 14 222 | 14 225 |
| 20 | 24 | 1 048 576 | 940 052 | 10 | 120 | 108 394 | 108 404 |

A plazo 24 en h=20 quedan 632 sin apoyo sólo en x, 107 524 sin apoyo sólo en y y 248 sin apoyo en ambos. Los 238 sin reunión de estos últimos ya estaban pendientes en el grafo. Comparando ambos métodos, los diez casos con reunión directa son los que añaden una obligación.

## Primera salida de las parejas sin apoyo

El primer J que da apoyo a alguno de los dos lados va de 25 a 62 entre las 248 parejas. Las diez reuniones directas tienen los siguientes mínimos.

| k | J | k | J |
|---:|---:|---:|---:|
| 1279957 | 25 | 1700821 | 27 |
| 1525717 | 25 | 1865813 | 25 |
| 1622101 | 26 | 1923157 | 53 |
| 1638703 | 30 | 1996885 | 25 |
| 1656661 | 39 | 2028847 | 27 |

Para k=1923157, ambos extremos alcanzan 236851553 al paso 20. La primera salida se produce al paso 53 de x=17308415, con llegada a 32047211. También se llega allí en cinco pasos desde el segundo extremo 113945636 de m=1406736. Esto completa la segunda obligación de esta fila. Para k=1774549, x=15970943 llega en 62 pasos a 14034593, primer extremo de 1559399. Es el último de los 248 mínimos. En este caso aún se requiere la primera obligación.

Con las diez salidas se descargan, bajo la hipótesis de inducción simultánea, los diez costes del cruce. La cuenta de 108 404 a plazo fijo sigue incluyendo esos diez. Los otros 238 necesitan además una reunión o apoyos para ambos lados. El máximo de esta franja no da una cota para otros índices ni resuelve los casos con un único lado sin apoyo.

## Controles y reproducción

[El censo de S](aisladas.cpp) guarda la unión de los sitios visitados por índices anteriores. Sólo añade los sitios del par actual después de consultar ambos extremos. [El cotejo](control_aisladas.py) parte de las fechas de las dos implementaciones de G. A los pendientes de G les quita los que tienen ambos apoyos. Para detectar los costes busca todas las reuniones directas con ambos lados altos y explora sus preimágenes. El resultado debe coincidir índice a índice con el censo de S, incluidos el lado y el indicador de reunión directa.

[La búsqueda de salidas](auxilios.cpp) conserva la fecha mínima de las visitas anteriores a los sitios de interés. Al pasar por 1 se puede detener el visitante, porque 1 y 2 ya están cubiertos por el extremo 2 de índice cero en fechas 1 y 0. Para cada k se contrasta el testigo con un segundo recorrido que excluye todas las visitas y cortes anteriores a J. Los [248 testigos](auxilios_20261216.txt) dan k, J, extremo actual a, fecha i, visitante b, fecha j y sitio z. Se cumple Tⁱ(a)=Tʲ(b)=z salvo que b=0 indique corte propio, con j=0. Para h=20 la huella de b20.txt en la evidencia es la de este archivo.

Con D en LEAN_PATH y los objetos hasta [CincoContactos](CINCO_CONTACTOS.md#reproducción), reutilizar los h12.txt, h16.txt y h20.txt del [cruce anterior](FECHAS_GRAFO.md#controles-y-reproducción) en D. Desde esta carpeta ejecutar

    lean --version
    for f in InyeccionRaices InduccionAisladas CruceAisladas
    do
        lean -o "$D/$f.olean" "$f.lean" || exit 1
    done
    for f in aisladas auxilios
    do
        g++ -std=c++17 -O3 -Wall -Wextra -pedantic "$f.cpp" -o "$D/$f" || exit 1
    done
    for h in 12 16 20
    do
        H=$h
        if [ "$h" = 20 ]; then H=24; fi
        "$D/aisladas" "$h" "$H" "$D/a$h.txt"
        "$D/auxilios" "$D/a$h.txt" 96 "$D/b$h.txt"
    done
    cmp "$D/b20.txt" auxilios_20261216.txt
    python3 -B control_aisladas.py \
        --bordes "$D/aisladas" "$D/auxilios" \
        --caso 12 12 "$D/h12.txt" "$D/a12.txt" "$D/b12.txt" \
        --caso 16 16 "$D/h16.txt" "$D/a16.txt" "$D/b16.txt" \
        --caso 20 24 "$D/h20.txt" "$D/a20.txt" "$D/b20.txt" \
        --salida "$D/cruce.jsonl"
    cmp "$D/cruce.jsonl" cruce_aisladas_20261216.jsonl

El control de bordes contrasta ambos programas con conjuntos explícitos de prefijos en 36 combinaciones, incluidas altura cero y fecha cero. Las [huellas y comprobaciones](evidencia_aisladas.txt) separan los teoremas de los conteos. Las [huellas de ambos prefijos](INDUCCION_HUELLAS.md) conservan todos los apoyos y reducen los 108 404 pendientes de h=20 a 52 627. La [criba de x](CRIBA_IZQUIERDA.md) restringe las parejas sin apoyo a siete clases necesarias si H≥20. La [reducción al plazo de 6h/5](TRES_CLASES_IZQUIERDA.md#inducción-simultánea) limita las obligaciones izquierdas a tres progresiones con el filtro de visitantes.
