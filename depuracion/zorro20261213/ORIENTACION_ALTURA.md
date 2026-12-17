# Ratón, Leonas, Cigarras y Vicuñas · Dos recorridos hacia delante

17 de diciembre de 2026 · C151, B142 y A141 · [Red de partida](GRAFO_TERMINALES.md) · [Lista con prioridad R](LISTA_TERMINALES.md) · [Población](CONTROL_CAMBIO_ALTURA.md) · [Evidencia](evidencia_orientacion.txt)

## Encuentro sin suponer que hay sumidero

Para positivos se usa T(a)=a/2 si a es par y (3a+1)/2 si es impar, incluso después de 1. Los lados son xₖ=9k+2 e yₖ=81k+20, de códigos 2k y 2k+1, para 0≤k<L y fechas 0…H. Sus conjuntos de terminales S(H,a) se forman por todas las bajadas P, D, R y V. Para cada selector fijo e de una hoja, un cₙ=24n+17 usado activa la [flecha](GRAFO_TERMINALES.md) de sₙ a e(18n+13).

**Dos lados admitidos a,b están conectados si y sólo si desde e(a) y e(b) se alcanza un mismo terminal siguiendo las flechas hacia delante.** Los dos recorridos pueden tener longitudes distintas o nulas. La relación de encontrarse contiene cada flecha y es reflexiva y simétrica. Para la transitividad, los dos puntos alcanzados desde el terminal intermedio se pueden comparar porque cada origen tiene a lo sumo un sucesor. Uno de ellos se alcanza desde el otro. La recíproca se obtiene olvidando el sentido. [EncuentroFlechas.menor](EncuentroFlechas.lean) aplica el criterio a la [inducción por elegidos](INDUCCION_IMPARES.md) para todo código w con ⌊w/2⌋<L.

## Coste tras ampliar la red

Fijar los lados antiguos y ampliar el conjunto con el mismo H. Contraer las componentes antiguas. Cada terminal ausente pasa a ser una pieza individual. Las piezas con elegidos antiguos llevan como marca su mínimo. Atravesar una pieza es gratis. Un salto entre dos piezas tocadas por el mismo prefijo nuevo cuesta uno.

El grafo contraído conserva a lo sumo un sucesor por pieza, omitiendo lazos. Una flecha que sale de una pieza antigua debe partir de un sumidero antiguo, y en ella hay a lo sumo uno. Una componente con ciclo antiguo carece de tal salida. Para cada lado, sus hojas ya son conexas usando sólo las flechas que activa él mismo, por la [prueba de las bifurcaciones](GRAFO_TERMINALES.md#las-bifurcaciones). Su proyección sigue siendo conexa. Recíprocamente, cada arista entre dos piezas procede de un prefijo nuevo que toca ambas.

**Dos extremos fijos.** En el grafo simple no dirigido hay a lo sumo dos caminos simples entre ellos. Cada componente finita tiene a lo sumo tantas aristas como vértices, luego a lo sumo un ciclo independiente. En cada camino se cubren las aristas consecutivas por tramos. Un tramo es válido si todas sus piezas están en un mismo prefijo nuevo.

El mínimo de tramos, tomado sobre esos caminos, es el mínimo de saltos. En efecto, cada salto se puede realizar por un paseo dentro de la proyección conexa de su prefijo. Se concatenan los paseos y se borran las vueltas entre vértices repetidos. Las aristas conservan en orden la etiqueta del salto y cada bloque restante es válido. En sentido inverso, cada tramo se cruza en un salto.

En un camino fijo se toma desde cada posición el tramo válido más largo. Permitir detenerse da una función de avance f que nunca retrocede. Es no decreciente porque los subtramos son válidos. Por inducción, tras n pasos ninguna otra elección supera f iterada n veces. [TramosAltura.exacto](TramosAltura.lean) formaliza la optimización de intervalos. La reducción del grafo a caminos es una prueba escrita.

## Cuándo se puede sumar el coste de los dos brazos

En un salto dirigido desde a hasta b se exige que un prefijo nuevo cubra un recorrido de flechas de a a b. Escribir D(a,b) para el número mínimo de esos saltos, infinito si faltan. Se admite D(a,a)=0. Para cualesquiera dos piezas a,b de distancia finita d,

    d ≤ mínimo sobre p de D(a,p)+D(b,p) ≤ d+1.

Para verlo, expandir los d saltos en paseos y mantener la posición de cada salto como etiqueta. Toda aparición r←s→t se elimina, pues r=t. Quedan dos brazos dirigidos hacia un punto común, con a lo sumo una etiqueta compartida en el giro. [GiroFlechas.exacta](GiroFlechas.lean) prueba esta forma de los paseos etiquetados. El coste se obtiene contando los bloques de una misma etiqueta. Si se permite un salto libre entre los extremos de los dos brazos, se recupera siempre d tomando el mínimo entre la suma anterior y

    D(a,p)+1+D(b,q), con p,q cubiertos por un mismo prefijo.

**Con prioridad R la suma sin corrección ya es exacta.** En efecto, cada prefijo nuevo se proyecta sobre un recorrido dirigido por la [regla de la lista](LISTA_TERMINALES.md). Para cada salto se puede elegir un solo sentido tomando las apariciones de sus dos extremos en ese recorrido. Al cancelar r←s→t, las aristas restantes de cada etiqueta conservan ese sentido. Ninguna etiqueta ha de pagarse en los dos brazos. No se ha supuesto que los recorridos sean acíclicos. Esta deducción de distancias es escrita.

## Un cambio de selector

Sea h=17, L=2^(h+1), H=20. Los mínimos elegidos 316151 y 281023 están en piezas antiguas distintas, de sumideros 3650283 y 34610095. Los une un solo lado nuevo de código 711338, valor 3201023. En la fecha 17 aparece c₄₈₆₇₀₄₄=116809073.

- Con el selector del [motor anterior](sumideros.cpp), de prioridad P, D, R, V, ambas piezas apuntan hacia 1539963. Hay distancia uno pero los dos brazos cuestan dos. Tampoco se consigue un elegido menor en un salto dirigido sólo desde 316151.
- Con prioridad R, 34610095 apunta a 3650283 y éste a 1539963. Un salto desde la pieza menor alcanza la de partida.

En h=14 el código 49879 ya está en la raíz ampliada 575899. El lado nuevo 70063 une su pieza con la de 41519. Es un ejemplo de por qué partir sólo de la pieza pendiente puede perder descensos aun cuando se permita cualquier número de saltos.

## Conteo condicionado

Se mantienen los [22676 mínimos antiguos](CONTROL_CAMBIO_ALTURA.md) de las franjas [L,2L), con L=2^(h+1) y H=⌊6h/5⌋. Se duplica L manteniendo H. Para los cruces se toman sólo los 10125 que conectan con alguna marca menor. El coste óptimo d parte de la pieza de w y se minimiza sobre esas marcas.

| h | Descienden | Sin descenso sólo hacia delante | Sólo hacia delante cuesta más | Óptimo desde una marca menor con R |
|---|---:|---:|---:|---:|
| 13 | 237 | 0 | 0 | 2 |
| 14 | 427 | 3 | 0 | 5 |
| 15 | 754 | 8 | 0 | 13 |
| 16 | 1421 | 8 | 1 | 12 |
| 17 | 2587 | 13 | 2 | 29 |
| 18 | 4699 | 32 | 3 | 64 |
| Total | 10125 | 64 | 6 | 125 |

La orientación desde w dio el mismo coste con los dos selectores en cada caso. En 10061 hay descenso y en 10055 se alcanza el óptimo. De los 64 perdidos, 50 ya están en la raíz ampliada. En 56 de los 64 basta un salto libre y en ocho se exigen dos. Los seis encarecimientos pasan de uno a dos. Los seis casos que exigían cuatro nuevos admiten los cuatro siguiendo el sentido de las flechas.

Con el selector anterior, en 120 se alcanza el óptimo desde una marca menor y sólo en el caso 316151 falla la suma sin corrección. Con prioridad R, 55 admiten ambos sentidos al coste óptimo. La unión de 10055 y 125 cubre los 10125. **En esta muestra siempre bastó un brazo con prioridad R.** La prueba de dos brazos no garantiza ese hecho en otras redes.

## Reproducción

El [motor](orientar_altura.cpp) comprueba que los grafos concretos son acíclicos. Contrae por sumidero, preserva las piezas sin marca y comprueba la conectividad de cada prefijo. En el árbol se cotejan la búsqueda en anchura, los tramos al extremo elegido y la combinación de dos brazos, permitiendo compartir un prefijo. Cada marca se propaga hacia la raíz por saltos máximos, anotando en cada antepasado el menor coste para alcanzarlo. Por coste se conserva la marca mínima. El [control](control_orientacion.py) cruza la existencia de descenso y las distribuciones de distancias con el censo previo. Las comprobaciones numéricas quedan fuera de Lean.

Partir de los archivos auxiliares de [cambio de altura](CONTROL_CAMBIO_ALTURA.md#reproducción) en el directorio temporal absoluto d. Desde esta carpeta ejecutar

    sh medir_orientacion.sh "$d" 13 18
    python3 -B control_orientacion.py "$d" "$d"

El [script](medir_orientacion.sh) cambia sólo la prioridad del selector en el encabezado del segundo cálculo. Comparar los [cruces](cruce_orientacion_20261217.jsonl), los [ejemplos](ejemplos_orientacion_20261217.txt) y las [huellas SHA-256](evidencia_orientacion.txt). Para las pruebas Lean, tras las dependencias de [cambio de altura](evidencia_cambio_altura.txt) compilar los módulos de la tercera línea de la evidencia de orientación en su orden.

Cada ejemplo contiene w, sumidero antiguo, d, coste dirigido desde w, flechas hasta la primera marca menor o la raíz, flechas hasta la raíz y marca de llegada por anchura. Siguen pares de código nuevo y pieza alcanzada. Tras cada barra se dan el coste desde una marca menor, la suma mínima de brazos y el mínimo con un salto libre, primero para el selector anterior y luego para prioridad R. El valor −1 indica ausencia.
