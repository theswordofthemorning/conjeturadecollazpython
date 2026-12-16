# Ratón, Leonas, Cigarras y Vicuñas · Dos metas por rama

16 de diciembre de 2026 · [Las tres familias](SALIDA_RACHA.md) · [Inducción anterior](CORTE_DERECHA.md) · [Evidencia](evidencia_salida_racha.txt) · [Cruce por fecha](cruce_salida_racha_20261216.jsonl)

**Para todo k positivo fuera del 19 módulo 32, las visitas con distinto predecesor al paso s+2 de y se deciden hasta j=24 mediante dos valores por rama.** Una vez calculados los árboles de las cuatro posibilidades, basta comprobar una división y el dominio del sitio inicial en cada hoja. Las cotas de desfase por sí solas eliminan 13 191 consultas en los 107 524 pendientes derechos de altura 20.

## Criterio exacto

Como en [dos relojes](SALIDA_RACHA.md#dos-relojes), T divide por 2 los pares y lleva los impares a (3n+1)/2, continuando tras 1. Para k>0 se toman y=81k+20, y+1=2ˢv con v impar y F=3ˢv. Un visitante A es 9l+2 para 0≤l≤k u 81l+20 para 0≤l<k.

Sea f el resto de F módulo 4. Si f=1, exigir s≥1. Definir i y B según la tabla y exigir j=d+i+2 con d≥0. En esta ficha i cuenta los pasos del tramo anterior a los dos forzados del visitante. El reloj de y está fijo en s+2. Cada columna de meta incluye su umbral.

| f | i | B | Tᵈ(A)=B−1 | Tᵈ(A)=3B−2 |
|---|---:|---|---|---|
| 1 | s−1 | (y+1)/2 | d≥12 | d≥15, i≥1 |
| 3 | s+1 | 2(y+1) | d≥16 | d≥18, i≥1 |

Alcanzar una de las dos metas bajo sus condiciones es necesario y suficiente para la entrada. Para k≡19 módulo 32 ya se conoce una visita en j=0 y s+2=5. Se trata aparte.

**Necesidad.** La [comparación de alturas](SALIDA_RACHA.md#comparación-de-alturas) da Tᵈ(A)+m=3ʷB. Por j≤24 se tiene d≤22 en la rama 1 y d≤21 en la rama 3. Las [tablas certificadas](TablasSalida.lean) dejan w=0 con m=1, w=1 con m=2 y una sola opción adicional, w=2 con m=4 en la rama 1 y d≥20. Para w=1, i=0 es imposible pues Tᵈ(A)+1 tendría que ser B. Para la opción adicional se requiere i≥2, como se comprueba sustituyendo i=0,1 en Tⁱ(9B−4)+1=3ⁱv con B=2ⁱv. Así j≤24 implica i=2 y s=3. Como f=1, sería k≡19 módulo 32.

**Suficiencia.** Para B=2ⁱv se tiene Tⁱ(B−1)+1=3ⁱv por la racha de impares. Para i positivo, B es par y T(3B−2)=T(B−1). Las dos metas conducen al valor de los [dos pasos forzados](SALIDA_RACHA.md#los-dos-pasos-forzados). [MetasSalida](MetasSalida.lean) verifica ambas implicaciones.

## Árbol inverso

En k=ut+r usar (u,r)=(2,1) para la rama 1 y (1,0) para la rama 3. Un nodo (a,b,g,c) representa la ecuación

    at+b = g·Tⁿ(A)+c.

La raíz empieza con n=d, g=1 y c=0. El par (a,b) es (81·3ʷ,51·3ʷ−m) para la primera rama y (162·3ʷ,42·3ʷ−m) para la segunda. Al quitar un paso se obtiene una de dos ecuaciones con n−1.

    par     (2a, 2b, g, 2c)
    impar   (2a, 2b, 3g, 2c+g)

El [árbol en Lean](ArbolSalida.lean) busca todas las profundidades hasta un máximo. Si quedan a lo sumo D pasos, se descarta un nodo en cualquiera de estos casos.

1. El máximo común divisor de a y g no divide b−c.
2. Se cumplen a la vez 2ᴰa≥3ᴰg·81u y 2ᴰ(b+g)≥3ᴰg·81r+2ᴰc. Esto contradice 2ᴰ(Tⁿ(A)+1)≤3ᴰ(A+1)<3ᴰ·81k para n≤D.

En cada profundidad se contempla también n=0. Para A=Cl+z y l+e≤k se prueban (C,z,e)=(9,2,0),(81,20,1). Se requiere que el máximo común divisor de a y gC divida b−c−gz. Si a≥gCu se requiere además b+gCe≤c+g(Cr+z). La falta de un sitio en una profundidad no impide explorar las dos ramas siguientes.

**Evaluación exacta.** En una hoja de profundidad d pedir at+b=gA+c con A en el dominio de visitantes. Para un t dado se prueba el cociente (at+b−c)/g, incluida la igualdad original. Como g siempre es impar, la primera ecuación hija exige A par y la segunda A impar. En ambas se recupera la ecuación del padre para T(A). La [prueba de la vuelta](ConsultaSalida.lean) itera este argumento hasta la raíz. Las podas conservan todas las soluciones y el último cotejo garantiza que cada aceptación sea una visita real.

## Inducción

Usar h=max(20,⌊log₂ k⌋), H=⌊6h/5⌋. [InduccionSalida.reduccion](InduccionSalida.lean) conserva la [obligación izquierda](TRES_CLASES_IZQUIERDA.md#inducción-simultánea) y modifica la [derecha](CORTE_DERECHA.md#qué-exige-ahora-la-inducción). Si hay apoyo en x se debe probar la reunión eventual sólo para índices que eviten tanto 12 módulo 27 como 19 módulo 32, sin corte propio ni visita en las fechas retenidas.

Para buscar una visita se conservan las fechas anteriores y se cambia la prueba en s+2. Al elegir la menor fecha alcanzada de y para un A fijo, toda igualdad en s+2 tiene predecesores distintos si j>0. Se pueden exigir los [umbrales y familias](SALIDA_RACHA.md#las-tres-familias) para todo j. Hasta j=24 se usan las metas de la tabla. Para j≥25 se conserva la prueba efectiva de coincidencia por el otro predecesor. La vuelta de cada opción garantiza que la nueva búsqueda es equivalente a la anterior fuera del 19 módulo 32.

## Conteos con plazo fijo

Se fija H=24 en los dos relojes, incluso en h=21 para el contraste. En cada franja 2ʰ≤k<2^(h+1) se emite sólo la fila j=0 cuando existe. Para los demás se enumeran todos los pares (j,A) de entrada por el otro predecesor. El primer sitio alcanzado de y se decide buscando cualquier visitante desde la fecha cero, sin exigir el mismo desfase. Las últimas cuatro columnas cuentan índices distintos.

| h | Filas (k,j,A) | Con entrada | Primera en s+2 | De éstas con j=0 | De éstas con j>0 |
|---:|---:|---:|---:|---:|---:|
| 20 | 33 317 | 33 277 | 27 382 | 27 224 | 158 |
| 21 | 66 651 | 66 573 | 54 859 | 54 508 | 351 |

El [recorrido numérico](salida_racha.cpp) invierte desde cada sitio. En el [control aritmético](control_salida_racha.py) se invierte cada meta sin las podas por altura de Lean. Para cada hoja se resuelve la congruencia lineal de t y se recorren sus índices en la franja. Se descartan intervalos enteros si el menor lado izquierdo ya supera el mayor derecho. Coinciden todas las filas (k,s,f,j,A) y se comprueban hacia delante. La primera fecha entre todos los visitantes se obtiene en el recorrido numérico.

**Consultas de los pendientes.** En h=20 se mantienen los 107 524 índices con apoyo sólo en x y sin reunión directa. El [cruce](cruce_salida_racha_20261216.jsonl) cuenta un voto por índice en cada fecha de y de 0 a 24. La columna formula usa el filtro previo de la racha. La columna copa añade en s+2 el plazo de la rama y, si se llega justo al borde, el resto de k de la familia. La primera cuenta 1 733 490 fechas y la segunda 1 720 299. El filtro elimina 3829 consultas en la rama 1 y 9362 en la rama 3. Tras decidir las 94 333 restantes en s+2 quedan 1 625 966 fechas distintas de s+2 por revisar. Es una cuenta de fechas, sin ponderar el coste de cada consulta. El conjunto de pendientes sigue intacto. La [clasificación en s+3](PRIMERA_TERCERO.md) usa estas fechas como punto de partida.

## Reproducción

Preparar los objetos de [la inducción anterior](CORTE_DERECHA.md#reproducción) y su a20.txt. Desde esta carpeta, con D en LEAN_PATH, ejecutar

    lean --version
    for f in DosTrasRacha PredecesorSalida BaseSalida ArbolSalida TablasSalida RamasSalida MetasSalida FamiliasSalida ConsultaSalida InduccionSalida
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -O3 -std=c++17 -Wall -Wextra -Werror salida_racha.cpp -o "$D/salida_racha"
    for h in 20 21
    do
        "$D/salida_racha" "$h" > "$D/salida$h.txt" || exit 1
    done
    python3 -B control_salida_racha.py "$D/salida20.txt" "$D/salida21.txt" "$D/a20.txt" "$D/cruce.jsonl"
    cmp "$D/cruce.jsonl" cruce_salida_racha_20261216.jsonl

La [evidencia](evidencia_salida_racha.txt) conserva los axiomas, versiones, huellas, bordes y frecuencias.
