# Ratón, Leonas y Cigarras · Cuántas fórmulas distintas quedan

15 de diciembre de 2026 · [Salidas largas](SALIDAS_LARGAS.md) · [Fantasmas](../raton20261212/PRUEBA_POR_FASES.md) · [Serie](cruce_terminos_salidas_20261215.jsonl)

**El número de términos distintos que se obtienen aplicando las 2ᴰ palabras de T a un entero formal fijo z es de orden 2ᴰ/√D.** Para cada D, ese número cuenta exactamente los orígenes que evitan una colección de reuniones equilibradas en la copa.

## Correspondencia exacta

Usar T(n)=n/2 para pares y (3n+1)/2 para impares, sin parar en 1. Dar a cada palabra de longitud D≥1 el mismo peso. Si se la aplica formalmente a z entero, sin exigir la paridad indicada, su resultado es C/2ᴰ. El peso u de la palabra cuenta sus entradas impares. Al aplicarla formalmente a z+W, el numerador pasa a ser 3ᵘW+C.

Para realizar las palabras como trayectorias en positivos tomar W=3ᴰq, con q>|z| entero en cualquier bloque de 2ᴰ consecutivos. Cada palabra ocupa un resto de q módulo 2ᴰ, pues las paridades de T recorren las palabras sin repeticiones y el multiplicador 3ᴰ es impar. Dos palabras del mismo peso u y con el mismo C exigen el mismo resto por la integridad de (3ᵘW+C)/2ᴰ. Por tanto son idénticas.

Para cada q comparar el sitio z+W con **todos** los sitios z+W/3ᵏ, 1≤k≤D. Hay encuentro equilibrado a distancia k cuando al cabo de D pasos coinciden los sitios y el visitante leyó k impares más. Se cumple la equivalencia

    hay encuentro equilibrado a distancia k
      ⇔ para el mismo C hay una palabra de peso u+k.

La necesidad se obtiene al cancelar 3ᵘW. Para la suficiencia la palabra de peso u+k aplicada al visitante acaba en el mismo entero. Esto obliga a que todos sus pasos sean legales. En efecto, la integridad de la expresión final fuerza la paridad correcta de la primera entrada al reducir el numerador módulo dos. Se quita el paso y se repite. [TerminosSalidas.lean](TerminosSalidas.lean) comprueba la legalidad invirtiendo desde el último paso y verifica la igualdad física bajo la condición de los coeficientes.

Queda sin encuentro exactamente el representante de mayor peso de cada C. Esta identidad usa la misma semilla en todas las comparaciones. Si Kᴰ(z) es el número de términos distintos, hay tantos como mínimo como palabras de peso ⌊D/2⌋. Para la cota superior basta contar los que fallan ya en k=1. En ese par, con x=z+W/3, el segundo sitio es 3x−2z y x tiene distribución binaria uniforme. Por [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md), para una constante absoluta A,

    binom(D,⌊D/2⌋) ≤ Kᴰ(z) ≤ A·[2+√ln(2+2|z|)]·2ᴰ/√D.

La cota vale también para z=0. Las dos cotas tienen el mismo orden en D para cada z fijo. El cociente 2ᴰ/Kᴰ(z) es la multiplicidad media al elegir **términos** uniformemente. Al elegir palabras, los términos de multiplicidad alta se observan con más frecuencia.

## Contraste en los sitios de referencia

| z | Palabras | Encuentros a distancia 1 | Alguna distancia de 1 a 16 | Términos distintos |
|---|---:|---:|---:|---:|
| −1 | 65536 | 35602 | 35632 | 29904 |
| −5 | 65536 | 8672 | 17424 | 48112 |
| −17 | 65536 | 4242 | 7317 | 58219 |

[El programa](terminos_salidas.py) genera las palabras formales y recorre por separado todas las trayectorias positivas del bloque q=|z|+1,…,|z|+2ᴰ. Compara en cada origen el conjunto completo de distancias. [Salida y axiomas](evidencia_terminos_salidas.txt).

    python3 -B terminos_salidas.py --referencias 1 5 17 --tope 16 --salida cruce_terminos_salidas_20261215.jsonl
    lean TerminosSalidas.lean

Cada origen auxiliar z+W que entra en la unión se reduce a un menor. Para usar el mismo argumento después de un prefijo hay que llegar al visitante z+W/3ᵏ desde alguien menor que el **origen anterior al prefijo**. Esa distinción explica por qué se separaron el [octavo nivel](SALIDA_OCHO.md) y los [niveles a la derecha](NIVELES_SIN_TOPE.md). El recuento no cubre todos los casos de los tres fantasmas de Ratón.
