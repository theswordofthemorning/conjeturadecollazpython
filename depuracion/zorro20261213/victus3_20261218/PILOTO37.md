# Ratón, Leonas y Vicuñas · El testigo del paso 37 en el padre de 212383

18 de diciembre de 2026 · [Pruebas en Lean](lean/Piloto37.lean) · [Axiomas](evidencia/axiomas_plazo.txt) · [Cálculo](control/piloto37.py) · [Contraste](control/contraste37.py)

## Qué se conecta

Para T en positivos, con paso par x/2 e impar (3x+1)/2, seguir aplicando la regla tras 1. Un visitante es un positivo menor que el origen n y su reloj está libre. En el padre P(t)=212383+589824t, tomar t=62+2²¹v con v≥0 entero. Se tiene

    n = 36781471  + 1236950581248 v,
    m = 33592851  + 1129718145924 v,
    z = 151167832 + 5083731656658 v,
    u = 50389277  + 1694577218886 v.

Para **cada v**,

    0 < m < n < min(2m, u, z/2),
    T³⁶(n)=z,     T(m)=u=(z−1)/3,     T²(m)=T³⁷(n)=z/2.

La palabra de n tiene 24 impares en los primeros 36 pasos. Su incremento es 18·2³⁶, lo que explica el de z, igual a 18·3²⁴. Las otras igualdades son de un paso. El núcleo comprueba [la progresión completa](lean/Piloto37.lean) y la condición de primera reunión con único visitante. Se cubre 2⁻²¹ del padre. Esta identidad también entra en una búsqueda de pendientes con dos impares inversos a fecha 37. Por tanto no se suma otra vez como ganancia sobre esa búsqueda.

## Cuándo es el primero y el único

Poner J y J₃ como en [Átomos](ATOMOS.md). En **densidad relativa sobre v**, el suceso

    J₃=J=37 y m es el único positivo menor que n que alcanza z/2

tiene frecuencia entre 0,761359500342 y 0,792728742336. Esta afirmación es una prueba escrita con cuentas enteras externas. A v=0 el [recorrido físico](evidencia/piloto29.csv) da J₃=J=37 y primera caída 39.

Para obtener el suceso basta excluir las visitas a los tres sitios z, 3z+1 y 2u. La primera exclusión impide reunión directa hasta 36. La segunda impide usar los dos lados hasta 36 por conservación de la terna. El sitio z/2 es mayor que n y sólo recibe de z y de u. A su vez, u>n sólo recibe de m y de 2u. Como m es múltiplo de tres, hacia atrás desde m sólo se duplica y 2m>n. Esto prueba suficiencia. Si se recibe visita a z o a 3z+1, el suceso falla porque hay visita permanente a u. Si se recibe en 2u desde un origen distinto de m también falla por falta de unicidad. En las progresiones usadas para la cota superior, los visitantes de 2u tienen pendiente distinta a la de m. En efecto el cociente entre pendientes sería 3·2ʲ/3ʷ para una ruta de j pasos y w impares, y no vale uno. Por tanto sólo puede haber una excepción por progresión. Esto basta para las densidades.

## Cómo se acotan todos los relojes

Los tres sitios y tienen incrementos 2ᶠ3ᵉ. Los datos (y(0),e,f) son (151167832,26,1), (453503497,27,1) y (100778554,25,2). Recorrer las inversiones legales hasta gastar e impares. Tras k pasos de los que w son impares, el incremento del visitante es 2^(k+f)3^(e−w). Para w≤e sólo hay una palabra con incremento ≤9·2³⁷. Es la del centro al tiempo 36 y devuelve el propio n. La condición se verifica durante el recorrido. Una palabra de incremento superior sólo da un número finito de excepciones.

Al retirar e impares, el incremento es 2^(37+d) con d≥4. Cada impar de una prolongación consume una cifra ternaria de v porque el coeficiente libre es unidad ternaria. El primer cruce que interesa tras j pasos más y w impares más exige

    2^(d+j) < 3^(2+w).

No cabe igualdad. Para w≤14 se obtiene la unión exacta de los restos de v alcanzados en el primer cruce. En cada progresión basta una desigualdad de pendientes para obtener visitante desde cierto índice. El [primer cálculo](evidencia/piloto37.txt) verifica además el orden en el primer representante. Para un cruce a w fijo el tiempo j sólo puede ser ⌊log₂(3^(2+w))⌋−d, por el cruce en la última letra impar. En los 30 pares de presupuesto previo se incluyen todos los casos que pueden cruzar con w≤14. En efecto con más pares el mejor precio al agotar e y añadir 14 impares seguidos sigue siendo insuficiente.

Para el extremo opuesto se cobra todo cruce posterior, sin restar solapes. Tras 320 pasos adicionales se acota lo abierto por el potencial de primer cruce. Una palabra abierta con w impares y j pasos adicionales aporta a lo sumo 81·3ʷ/4^(d+j), incluyendo el peso de su clase. La suma de ese potencial se conserva en las dos continuaciones mientras no se retira una palabra. Las ramas anteriores al agotamiento de e que superaron 30 pares se cobran con el cuadrado de la razón entre las ganancias actual y necesaria, multiplicado por (12/5)^(e−w) si faltan e−w impares. En efecto, antes de cada impar los números posibles de pares tienen una paridad fija y la suma de ganancias al cuadrado relativas es ≤(9/4)/(1−1/16)=12/5.

Para justificar el uso de pendientes se puede trabajar primero con un límite finito común de reloj y luego aplicar [imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md), pues los tres objetivos son inyectivos de tamaño lineal. Esto da también existencia de la densidad del suceso al aumentar el plazo de los visitantes.

## Verificación independiente

El [segundo cálculo](evidencia/contraste37.txt) invierte por bloques de pares terminados en impar, determina cada resto de v de una vez por el numerador de la palabra y resta extensiones de primeros cruces al total binomial. Quedan los mismos 6242, 1541 y 2465 nodos y la misma unión de 991372 restos entre 4782969. El coste de los cruces largos coincide por sitio. Para lo que excede los 30 pares la segunda cuenta conserva la paridad de los hermanos omitidos, lo que da la cota inferior algo mejor citada arriba. El [procedimiento](CONTROL_PLAZO.md) conserva ambas cifras.
