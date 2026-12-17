# Ratón, Leonas, Cigarras y Vicuñas · Reconstrucción de una componente a todos sus techos

17 de diciembre de 2026 · C219, B210 y A209 · [Árbol](CORTE_INVERSO.md) · [Flecha](FLECHA_LOCAL.md) · [Evidencia](evidencia_componente_local.txt)

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Fijar M<cₙ=24n+17. Si el árbol inverso de la primera marca n se agota al llegar al nivel h, sea C la lista de vértices 1≤x≤M encontrados a profundidades i<h. Si es no vacía, es toda una componente. Para cada vértice se conoce el itinerario desde x hasta su entrada 36n+26 o 108n+80 inclusive.

## Las conexiones anteriores están en la misma lista

Para H≤M y x∈C con x≤H, recorrer su itinerario guardado hasta la primera entrada de índice k con cₖ>H. Llamar e_H(x) a ese k. Siempre se encuentra, a más tardar en la entrada final. Entonces, para 1≤y≤H,

    Red H x y  ⇔  y∈C y e_H(y)=e_H(x).

En efecto, toda conexión bajo H persiste bajo M y conserva la primera marca bajo H. La igualdad de marcas implica la conexión por el [detector](DETECTOR_TECHO.md). Basta guardar los récords estrictos de índice del itinerario en orden de aparición, pues la primera superación de cada umbral es uno de ellos.

También se reconoce toda fuente de C con operaciones de longitud acotada. Si x+1=2ʳv con v impar, entonces r<h porque las primeras r entradas son impares y el itinerario termina en un par. Se comprueba si x es 3 o 7 módulo 12 y 3ʳv≡3 módulo 4. En ese caso x=sₖ con 36k+27=3ʳv. [ComponenteLocal](ComponenteLocal.lean) prueba la disponibilidad de cada marca anterior, la equivalencia de conexión y r<h.

## Flechas y cadena exacta

Para cada precio cₖ∈C, las dos ramas sₖ y dₖ=18k+13 están en C y bajo H=cₖ−1. Para cada una tomar el menor y∈C bajo H con su misma etiqueta e_H. Los dos mínimos dan la [flecha](FLECHA_LOCAL.md). No pueden coincidir en una componente con marca n de precio superior a M. Un cierre k impone un ciclo de T por 27k+20 sin visitas de precio superior a cₖ, y dₖ pasa directamente a ese ciclo. En particular carecería de primera marca bajo M.

Recíprocamente, si una flecha activa de fuente sₖ está en C, también está cₖ, por la conexión de cₖ con sus ramas. Así se recuperan todas las flechas internas. Partiendo del mínimo de C se obtiene la cadena hasta sₙ, y los demás terminales quedan en circuitos. Si M=cₙ−1 y la [decisión en n](FLECHA_LOCAL.md) completa circuito, esa cadena entera, con la nueva flecha de vuelta al mínimo, es el circuito de máximo n.

Para identificar tamaños no hace falta construir una red exterior a C. Incluso si hay una cantidad grande de pares de vértices a comparar, todas las decisiones se toman usando valores que ya están en los itinerarios, los índices de sus entradas y las etiquetas de las fuentes.

## Cotejo

El [control](control_componente_local.py) calcula las listas por el árbol y las etiquetas por récords. En paralelo obtiene las componentes mediante todas las bajadas y las flechas por el emparejamiento acumulado. En las listas completas exige igualdad de los conjuntos de vértices, las flechas y el orden de las cadenas. Para cada circuito vuelve a su techo anterior y coteja la cadena obtenida con la vuelta cortada.

A techo 262144 y h=32 quedan 103 cadenas y 67 circuitos sin reconstruir. A h=128 se verifican las 10923 cadenas de 12244 nodos y los 7898 circuitos de 9601 nodos. Las componentes con marca exterior en el primer grupo reúnen 46609 vértices de la red, entre terminales y no terminales. La identificación de las flechas usa la prueba escrita y los criterios formales previos. Los datos del control son finitos.
