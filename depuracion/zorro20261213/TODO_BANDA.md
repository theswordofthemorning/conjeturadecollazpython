# Ratón, Leonas, Cigarras y Vicuñas · Techos mínimos distintos y picos antes de caer

17 de diciembre de 2026 · C150, B141 y A140 · [Resultado anterior](TODO_DOBLE.md) · [Control](evidencia_todo_banda.txt) · [Verificación limpia](evidencia_limpia_banda.txt)

Sea **X≥2^4194304** entero y M=⌊X^(28/25)⌋. Hay **más de X^0,8539** enteros distintos 1<m≤X con las tres propiedades simultáneas

    M < H(m) < 16M,       2M < P(m) < 72M,       τ(m) < X^0,2101.

**Todos esos H(m) son distintos y congruentes con 17 módulo 24.** En particular, el mismo límite inferior cuenta alturas en las que se fusionan dos componentes con un mínimo pequeño que además cae pronto en T. La prueba completa está en [TodoBanda.todo](TodoBanda.lean). El inicio es suficiente y las constantes superiores admiten posibles mejoras.

## Significado

T(x)=x/2 en los pares positivos y (3x+1)/2 en los impares positivos, prolongado tras 1. Se parte en fecha cero. τ(m) es el primer j tal que Tʲ(m)<m. P(m) es el máximo de Tⁱ(m) para 0≤i≤τ(m). El [precio H(m)](PRECIO_MINIMO.md) es el menor techo que admite un camino desde m a algún positivo menor en la red P, D, R, V e inversas. El camino puede tener cualquier longitud y su destino puede diferir de T^τ(m).

Para cada índice de la familia, el enunciado de Lean da el entero m, el índice n del precio óptimo H(m)=24n+17 y la fecha j=τ(m). Comprueba por separado la inyectividad de m y de n. El pico se expresa con un testigo antes de j y una cota para todas las fechas hasta j. La conclusión no presupone que m llegue a 1.

## La ruta desde el mínimo

En la [familia de primeras marcas](MARCA_ACOTADA.md) fijar un índice a, con M<cₐ=24a+17<16M, y z=27a+20. Para un mínimo m bajo M con esa primera marca, sea v la fecha del primer evento. El valor Tᵛ(m) puede ser **36a+26 o 108a+80**, aunque el origen auxiliar utilizado al contar produjo el primero. Ambos superan 2M y tras dos pasos llegan a z.

Hasta el regreso bajo m no hay ningún evento exterior al nuevo techo cₐ. Antes de v no había siquiera un evento exterior a M. En v se acaba de activar el índice a. En v+1 la entrada es 18a+13 o 54a+40, ambas incompatibles con un evento. Desde v+2 y hasta el regreso, las entradas no superan z y quedan por debajo del primer valor que podría producir una marca más cara.

Sea j la primera caída. Se tiene v<j porque el [mínimo bajo M](AntesDelEvento.lean) no puede bajar antes del primer evento. Por el [criterio de conexión](DETECTOR_TECHO.md), m y Tʲ(m) están conectados bajo cₐ. Este da una cota superior para H(m). Puede haber una ruta más baja. La minimalidad bajo M da la desigualdad inferior estricta y el [teorema de los precios](PRECIO_MINIMO.md) individualiza el índice n.

En el mismo tramo, [PicoOrdinario.parHasta](PicoOrdinario.lean) da 2(Tⁱ(m)+1)≤9(cₐ+1) para entradas pares. Una entrada impar va seguida de una mayor y la última entrada ya está por debajo de m. Por inducción hacia atrás el límite vale en todo el tramo. Como cₐ<16M, todas las entradas son menores que 72M. El evento en v prueba la cota inferior. [TramoAcotado](TramoAcotado.lean) verifica estas afirmaciones sin hipótesis sobre la continuación de la órbita.

## Cantidad y tiempo

Se usa el mismo corte del [teorema de una sola cota](TODO_DOBLE.md). Con h=⌊log₂ X⌋, k=h−3−⌊39h/100⌋, l=⌈80441k/200000⌉, se cumple 7l≤3(k+1). La condición de prefijos en el regreso cuesta dos bits en [VolumenBanda](VolumenBanda.lean). Quedan cinco bits de reserva al inicio. Se conservan los [dos descartes](PESO_DESCARTES.md) para mínimos pequeños y tardíos. [BandaMinimos](BandaMinimos.lean) mantiene cada índice a hasta obtener la primera caída, y [FamiliaBanda](FamiliaBanda.lean) prueba

    cantidad ≥ 2^(⌈8539h/10000⌉+1),       τ(m) < 2^⌊2101h/10000⌋.

Pasar a potencias naturales de X da las dos comparaciones estrictas del enunciado.

## Verificación

    python3 -B control_todo_banda.py --limites 2 31 64 256 1024 4096 16384 32768 --pasos 256
    python3 -B verificar_todo_doble.py --banda --lean "$(command -v lean)" --hilos 2

El [control de red](control_todo_banda.py) calcula M exactamente y selecciona mínimos con caída en los primeros 256 pasos, altura de evento en el rango indicado y regreso sin rebote sobre z hasta caer. Se comprueban las conexiones añadiendo cada vértice a la red. Se obtuvieron 80 casos entre los ocho ensayos. En dos de ellos H(m)<cₐ. Estos ejemplos comprueban la implicación finita sobre rutas y picos. El umbral de abundancia queda fuera de esos ensayos.

La [reconstrucción limpia](verificar_todo_doble.py) recompila en un directorio temporal y consulta el enunciado, los predicados y los axiomas. TodoBanda.todo utiliza propext, Classical.choice y Quot.sound.
