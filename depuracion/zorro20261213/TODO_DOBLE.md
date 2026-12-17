# Ratón, Leonas, Cigarras y Vicuñas · Cantidad, plazo y techo en un único teorema

17 de diciembre de 2026 · C147, B138 y A137 · [Construcción](CAIDA_DOBLE.md) · [Control de parámetros](evidencia_todo_doble.txt) · [Reconstrucción limpia](evidencia_limpia_doble.txt)

Para **todo entero X≥2^4194304**, hay **más de X^0,8539** enteros distintos 1<m≤X que cumplen simultáneamente las condiciones siguientes.

1. Su primera caída estricta en T ocurre antes de X^0,2101 pasos.
2. Antes de esa caída se visita un entero mayor que X^1,12.
3. Todo camino en la red desde m hasta cualquier entero menor que m pasa por un entero mayor que X^1,12.

El enunciado [TodoDoble.todo](TodoDoble.lean) queda formalizado con la sola hipótesis de tamaño. La garantía es de abundancia para una familia. No se garantiza que cada entero descienda ni que alguno de los seleccionados llegue a 1.

## Qué se mide

T(x) es x/2 en pares y (3x+1)/2 en impares positivos, prolongado después de 1. T⁰ es la identidad. La primera caída es el primer j con Tʲ(m)<m. El [tiempo](TodoDoble.lean) cuenta pasos de T, de modo que una entrada impar incluye la división por dos.

La red [Red L](TechoTerminal.lean) admite caminos finitos en [1,L], con las cuatro bajadas [P, D, R y V](VecinasPrefijo.lean) y sus inversas. Las bajadas son la división por dos en pares, (3x+1)/4 para x>1 congruente con 1 módulo 4, (2x−1)/3 para x congruente con 2 módulo 3, y ⌊x/2⌋ para x impar mayor que uno si F(x)≡1 módulo 4. Aquí x+1=2^r v con v impar y F(x)=3^r v. La condición sobre la red cubre cualquier longitud de camino.

Muchos B P es la existencia de una inyección desde los naturales i<B a enteros que cumplen P. Las tres comparaciones son estrictas y se expresan mediante potencias naturales.

    X^8539 < B^10000,     j^10000 < X^2101,     X^28 < L^25.

La misma comparación que para L se impone al valor alcanzado antes de cada caída. Esta forma elimina cualquier dependencia de redondeos de punto flotante.

## Cadena de la prueba

1. [OctavaDoble](OctavaDoble.lean) elige el entero M con M^25≤X^28<(M+1)^25 y acota M para h=⌊log₂ X⌋. [ElegirPesoDoble](ElegirPesoDoble.lean) toma el menor r con 8·2ⁱM≤3^r X, donde i=⌊39h/100⌋. Calcula el rango permitido para el peso de ascenso y comprueba el regreso bajo 2^⌊0,89887h⌋.
2. [Los dos binomiales](BINOMIALES_CAIDA.md) garantizan suficientes palabras para [la doble barrera](DOBLE_BALOTA.md). Los [descartes](PESO_DESCARTES.md) permiten perder 2^E mínimos demasiado pequeños y otros tantos con espera larga, donde E=⌈8539h/10000⌉.
3. [FamiliaDoble.octava](FamiliaDoble.lean) aplica [CaidaDoble.minima](CaidaDoble.lean). Quedan al menos 2^(E+1) mínimos bajo M que alcanzan un menor en menos de 2^⌊2101h/10000⌋ pasos.
4. [TodoDoble.pasar](TodoDoble.lean) elige la primera caída. La [minimalidad](MinimosTecho.lean) impide todo camino a un menor bajo M y obliga a un pico anterior a la caída. Comparar con los dos extremos de la octava da las potencias anunciadas.

## Reproducción

    python3 -B control_todo_doble.py --octavas 64 255 512 1024 --potencias 4194275 4194325 8388625
    python3 -B verificar_todo_doble.py --lean "$(command -v lean)" --hilos 2

El [primer control](control_todo_doble.py) usa raíces por bisección en ambos extremos y el punto medio de cuatro octavas. En los tres anchos mayores usa X=2^h y h múltiplo de 25 para calcular M exactamente. El margen de regreso en bits es 21, 22 y 53, respectivamente. Los ejemplos cortos dan márgenes negativos, por lo que sirven para separar la elección de r de la garantía de regreso.

El [segundo control](verificar_todo_doble.py) genera las cuatro tablas auxiliares y recompila las dependencias en un directorio temporal con Lean 4.32.2. Imprime el enunciado, las definiciones relevantes y los axiomas de TodoDoble.todo. La evidencia incluye una huella SHA-256 de los nombres y fuentes en orden de compilación. Los axiomas son propext, Classical.choice y Quot.sound.

La [versión con techos distintos](TODO_BANDA.md) conserva los exponentes y añade cotas superiores para el precio óptimo y para el pico hasta la primera caída.
