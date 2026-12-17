# Ratón, Leonas, Cigarras y Vicuñas · Cambiar de visitante en valoraciones altas

17 de diciembre de 2026 · C160, B151 y A150 · [Fuente 3p](FUENTE_ENTRANTE.md) · [Evidencia](evidencia_tope_entrante.txt)

## Cota restante

**En las 502 clases de p módulo 6561 cubiertas por la fuente 3p, existe un origen de código elegido menor que 2p+1 cuya órbita visita yₚ=81p+20 en a lo sumo 30 pasos. En la red con límite p+1 basta el plazo 27 para el descenso.** Estas cotas son suficientes. No se afirma que sean óptimas.

Se usa T en positivos, a/2 para pares y (3a+1)/2 para impares, prolongado después de 1. Se permiten todas las [bajadas](LISTA_TERMINALES.md) desde cada fecha 0…H. Para reproducir la selección, escribir 4p+1=3ᵃu con 3∤u y Q=2^(a+2)u. Basta una de las siguientes condiciones.

- a≥6.
- a=5 y Q≡1 módulo 3.
- Q≡7 módulo 27.
- a≥1 y Q≡17 módulo 27.

## Hasta a=18

Tomar el [origen distinguido de la fuente 3p](FUENTE_ENTRANTE.md). Tiene código menor en las clases indicadas. En la fecha a+1≤19 se llega a c=72p+17 o a 2c+1. En el segundo caso V permite bajar a c. En ambos se comparte por D la rama de 54p+13 con yₚ.

Para la visita ordinaria se usan T³(c)=yₚ y T⁴(2c+1)=yₚ. En particular, en este tramo bastan 23 pasos. [TopeEntrante.baja](TopeEntrante.lean) comprueba las dos posibilidades.

## A partir de a=19

Escribir 4p+1=3¹⁹v. Usar en su lugar el lado izquierdo

    l=2²⁸v−9,    xₗ=9l+2=9·2²⁸v−79.

Se tiene 0<l<p por 2³⁰<3¹⁹ y v≥1. El índice l es 7 módulo 8, así que corresponde a un código elegido, usando la representación derecha de xₗ cuando proceda. En ambos casos el código es menor que 2p+1.

El residuo 2²⁷−79=134217649 pasa en 27 pasos a 3¹⁹−1=1162261466 con 19 entradas impares. Como xₗ=(2²⁷−79)+2²⁷(18v−1), la [fórmula de traslación](Reinicios.lean) da

    T²⁷(xₗ)=3¹⁹−1+3¹⁹(18v−1)=18(4p+1)−1=72p+17.

Se comparte la rama en fecha 27 y se visita yₚ en fecha 30. [TopeEntrante.traslado, alta y tope](TopeEntrante.lean) prueban la identidad, los límites y el enunciado conjunto. Para a entre 19 y 26 el primer visitante ya da un plazo no mayor que 27. El cambio permite tratar a arbitrariamente grande sin aumentar el plazo.

## Control independiente

    python3 -B control_tope_entrante.py --indices 52488 --exponente 240

El [programa](control_tope_entrante.py) reconstruye el primer visitante por las ramas y los demás por la fórmula del índice. Recorre T directamente y comprueba tanto la hoja compartida como la visita. Los primeros 52488 índices incluyen 4016 certificados. Se añaden 3760 pruebas para a de 6 a 240 con u coprimo con tres entre 1 y 96 que haga entero p. La [evidencia](evidencia_tope_entrante.txt) conserva por separado el recuento y los axiomas.
