# Ratón, Leonas, Cigarras y Vicuñas · Cuántos lados hay que prolongar

16 de diciembre de 2026 · C113, B104 y A103 · [Orden](ORDEN_HUELLAS.md) · [Cifras](prolongaciones_20261216.txt) · [Caminos](testigos_prolongaciones_20261216.txt) · [Cruces](cruce_prolongaciones_20261216.jsonl) · [Evidencia](evidencia_prolongaciones.txt)

## Coste por lados

En T positivo, par a x/2 e impar a (3x+1)/2 incluso tras 1, tomar h=13…21, L=2^(h+1), H=⌊6h/5⌋. En la red inicial de xₖ=9k+2 e yₖ=81k+20 para k<L se prolongan hasta H+5 sólo los lados que se decida pagar. Cada código prolongado cuesta una unidad. Se conserva un voto por componente inicial con mínimo elegido w en [L,2L), la misma población del [control de flechas](CONTROL_TRANSICION.md).

| Lados necesarios | Algún elegido menor que w | Algún elegido menor que L |
|---:|---:|---:|
| Uno | 41 265 | 40 762 |
| Dos | 164 | 248 |
| Tres | 0 | 1 |
| Sin conexión requerida al plazo | 96 765 | 97 183 |
| Total | 138 194 | 138 194 |

En el 99,60 % de los descensos basta un solo lado. Para bajar de franja se necesitan tres lados en un caso. En h=14, w=57415 pasa por las componentes de códigos mínimos brutos 49105 y 26577 hasta la base. Prolongar 57415 cinco fechas, 49105 tres y 53879 cuatro es suficiente. La búsqueda exhaustiva descarta cualquier pareja.

## Quién puede aportar por sí solo un descenso

| Condición | Mínimos |
|---|---:|
| Basta prolongar el mismo código w | 36 822 |
| Basta algún lado de la componente inicial de w | 40 910 |
| Basta algún lado de una componente con elegido menor | 519 |
| Sirven ambas direcciones anteriores | 164 |
| Basta algún lado de una tercera componente para tocar a ambas | 17 |

Los grupos se solapan. En 4 088 mínimos sirve la componente propia y falla el código w a ese plazo. Los 164 que admiten cualquiera de las dos direcciones son disjuntos de los 164 que necesitan dos lados. Las 17 soluciones por terceros a cinco fechas admiten también alguna otra solución por uno de los extremos. A plazos intermedios el [tercero puede ser indispensable](TERCERO_EXTERIOR.md).

En 96 204 votos se activa la salida del sumidero, pero en sólo 96 193 algún lado de esa componente produce una hoja exterior en el plazo considerado. En los 162 descensos sin apertura, un solo lado de una componente con elegido menor logra la conexión.

## Todas las componentes y todos los terminales

Antes del filtro por mínimos, 167 964 lados distribuidos en 164 279 componentes añaden algún terminal exterior en las nueve redes. Las huellas externas no vacías se ordenan por inclusión estricta al quitar empates. Hay 141 911 componentes con una sola etapa, 22 008 con dos y 360 con tres. Se comprobó que las listas de cada lado son prefijos sin saltos de la lista de su componente. La [cota general](RITMO_HUELLAS.md) explica por qué no hay cuatro. Se conservaron separadas las hojas de otras componentes que ya estaban conectadas entre sí.

## Cómo verificar

Desde esta carpeta, con R, Q y S rutas absolutas de trabajo, cortes y salida, producir primero los cortes de [medir_transicion.sh](medir_transicion.sh) con Q y alturas 13 21 si no se conservaron. Después ejecutar

    sh medir_prolongaciones.sh "$R" 13 21 5
    sh medir_hojas_prolongadas.sh "$R" 13 21 5
    python3 -B control_prolongaciones.py "$R" "$Q" "$S"
    python3 -B testigos_prolongaciones.py "$R" "$Q" "$S/testigos_prolongaciones_20261216.txt"
    python3 -B control_terceros.py "$R" "$Q"
    python3 -B control_ritmo.py 32768 10

[Intersecciones](prolongaciones.cpp) detiene la exploración al tocar un nodo antiguo, y [flechas](hojas_prolongadas.cpp) conserva las hojas exteriores concretas. Se cotejan el código inicial, su componente y la primera fecha de cada contacto después de identificar terminales de una misma componente antigua. Cada lado prolongado conecta un conjunto que incluye la componente propia, las otras alcanzadas y los terminales nuevos. Prolongarlo equivale a permitir el paso entre cualesquiera dos miembros de ese conjunto.

[El primer cálculo](control_prolongaciones.py) usa un representante máximo por componente, comprueba la partición con todos los lados y con los sumideros del corte final, y busca distancias en el grafo de pares. [El segundo](testigos_prolongaciones.py) recorre en anchura las incidencias individuales de todos los lados, sin elegir representantes. El menor coste es la menor cantidad de conjuntos necesaria en un camino. Un camino mínimo no vuelve a pagar el mismo conjunto porque puede saltar desde la primera entrada hasta la última salida en un paso. Los códigos brutos de las componentes son los menores antes de filtrar elegidos. En la segunda búsqueda los terminales nuevos se representan por el negativo de su valor.

Las seis series guardan, por altura y plazo inicial, los pares de sucesos de un lado suficiente y cualquier descenso, un lado suficiente para bajar de franja y cualquier bajada de franja, el código propio y la componente propia, las dos direcciones, una tercera componente y cualquiera de los extremos, activación de la salida y aportación de algún terminal exterior propio. Las mediciones finitas no dan un límite universal de lados necesarios.
