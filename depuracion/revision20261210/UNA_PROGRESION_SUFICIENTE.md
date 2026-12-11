# Vicuñas. Qué permite estudiar una sola familia

La elección de buscar reglas finitas para clases infinitas quedó registrada en julio como el [cuarto camino de Omar](../../PREMISA_DE_INVESTIGACION.md). El mapa actual de cobertura describe nueve familias o subfamilias que pueden solaparse. El número depende de cómo se agrupan los enteros. La partición en pares e impares ya cubre todos los positivos.

Para el atajo T sobre los positivos, si todo m≥2 desciende o encuentra la órbita de algún a<m en tiempo finito, entonces todos llegan a 1. En efecto, el menor entero que nunca llegara a 1 tampoco podría encontrar la órbita de un menor, porque desde el sitio común compartiría su futuro. Las órbitas que repiten un valor antes de llegar a 1 quedan en un ciclo ajeno a 1. Las que evitan 1 y nunca repiten tienden a infinito, ya que sólo hay un número finito de enteros bajo cualquier techo. Una órbita de esta segunda clase todavía puede subir y bajar.

Hay otra manera de reducir las familias. Si las órbitas de una sola progresión aritmética infinita convergen **todas**, eso ya implica Collatz. Kenneth M. Monks probó que toda progresión aritmética no constante es suficiente, en el sentido de que cada órbita positiva se encuentra con la de algún miembro. La elección de qué investigar en el laboratorio y el antecedente de este teorema se documentan por separado. [Monks, teorema 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)

## Un enlace explícito para las rampas

Fije K≥1, J≥0 y v módulo 3ᴶ. Elija los orígenes m que empiezan exactamente con K salidas impares y satisfacen m≡v mod 3ᴶ. Para **cada** destino x>0 coprimo con tres, hay un origen de esa familia cuyo camino hasta x consiste en K salidas impares y e divisiones consecutivas, con

    1 ≤ e ≤ P = 2·3^(K+J−1),
    m = 2ᴷ(2ᵉx+1)/3ᴷ − 1.

La condición del origen equivale a pedir 2ᵉx≡3ᴷ(v+1)2⁻ᴷ−1 mod 3^(K+J). El lado derecho es una unidad. Como 2 tiene orden P en ese grupo, hay un único e de 1 a P para cada x. La prueba del orden parte de v₃(4−1)=1 y de que elevar 1+3ʲu al cubo aumenta en uno la valoración de su diferencia con 1 para j≥1 y 3∤u. El entero (2ᵉx+1)/3ᴷ es impar y positivo. Así m tiene la rampa anunciada y tras K pasos vale 2ᵉx. Los x divisibles por tres alcanzan una unidad tras dividir hasta su primer impar y efectuar la salida impar. Esto extiende la suficiencia a todos los destinos.

Entre las clases de x coprimas con tres, el primer e toma cada valor de 1 a P exactamente una vez. El peor plazo P es por tanto exacto para estas palabras. Los orígenes de la misma forma que llegan al mismo x se obtienen sumando múltiplos de P a e y son cada vez mayores. Para x grande el primer origen es menor que x exactamente en las clases con 2^(K+e)<3ᴷ. La densidad relativa a los destinos coprimos con tres es **⌊K log₂(3/2)⌋/P**. Cada clase tiene sólo un borde finito posible porque su origen es una función afín de x y la pendiente nunca es uno.

Para K=2, J=1 y v=0 se obtiene la progresión **m≡3 mod 24**, es decir 3,27,51,75,… El 27 llega al 31 por 27,41,62,31. El 3 llega al 1 por 3,5,8,4,2,1. Sólo una de las 18 clases de destinos coprimos es alcanzada por un origen menor para x grande con el recorrido prescrito.

Si se permiten [cinco pasos del destino](ENLACE_A_CINCO_PASOS.md), un miembro de la progresión de tamaño ≤4096x+2275 siempre alcanza su órbita. Con este enlace basta una caída por un factor 8192 en cada miembro grande de la progresión.

Para una inducción dentro de esta progresión bastaría que cada miembro llegara a 1 o encontrara la órbita de **otro miembro menor**. Si el menor que lo visita está fuera de la progresión, el enlace de vuelta puede tener un origen mayor. El ejemplo más simple de esta distinción son los pares: todos descienden en un paso y la convergencia de todos los pares todavía equivale a Collatz. La suficiencia establece qué conjunto basta estudiar; la demostración de convergencia en ese conjunto sigue pendiente. [Programa](cotejar_una_progresion_suficiente.py) y [evidencia](evidencia_una_progresion_suficiente.txt).
