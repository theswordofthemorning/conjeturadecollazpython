# Ratón, Leonas, Cigarras y Vicuñas · Espaciado al terminar en un paso impar

17 de diciembre de 2026 · C172, B163 y A162 · [Cola de la ganancia](../revision20261210/COLA_EXACTA_GANANCIA.md) · [Evidencia](evidencia_separacion_ternaria.txt)

Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos. En una palabra **inversa**, el primer bit elige el primer retroceso desde la raíz y. El cero envía z a 2z y el uno a (2z−1)/3 cuando es entero. También se considera la legalidad en los enteros ternarios ℤ₃, con probabilidad de Haar π. Una clase módulo 3ʳ pesa 3^(−r).

Para una palabra de longitud j, r unos y numerador Q, la preimagen es

    (2ʲ y−Q)/3ʳ.

Inicialmente j=r=Q=0. Al agregar un bit e se cambia Q por 2Q+e·3ʳ y después r por r+e. La palabra es legal exactamente en la clase 2ʲ y≡Q módulo 3ʳ. La congruencia implica las de todos los prefijos, pues en cada retroceso de la recurrencia se puede cancelar el factor dos módulo la potencia anterior de tres. A cada nuevo uno la clase queda contenida en la previa.

## Sumar las correcciones en una clase

Fijar j,r y una clase de raíz módulo 3ʳ. Considerar N palabras distintas que terminan en uno y son legales en esa clase. Entonces

    Σ (Q+2ʲ) ≥ 3ʳ N².

En efecto, la paridad de Q recupera el último bit. Con r conocido se deshace la recurrencia, así que los numeradores son distintos. La separación por 3ʳ de los numeradores de una misma clase es el argumento de espaciado a longitud fija usado en [Weaver 146, §§1 y 5](https://rstation.ai/problems/collatz/papers/146/v1), que remite a la inyectividad de los desplazamientos. Aquí todos los Q son impares por el último paso, de modo que la diferencia positiva es al menos **2·3ʳ**.

Por inducción Q+2ʲ≥3ʳ incluso sin condición final. Al ordenar los numeradores, el término de índice i, desde cero, aporta al menos (2i+1)3ʳ. Al sumar se obtiene la cota. En particular, con A=3ʳ/2ʲ y B=Q/2ʲ, se tiene Σ(B+1)≥A N². La unidad añadida permite usar el cuadrado sin restar un error por palabra.

[SeparacionTernaria](SeparacionTernaria.lean) prueba la inyectividad, la cota individual, la separación y la suma para una enumeración ordenada. En Lean el último bit se guarda a la cabeza. La equivalencia entre la clase y la legalidad se ha justificado por escrito.

El [control](control_separacion_ternaria.py) reconstruye enteros positivos en cada clase, comprueba cada paso volviendo a aplicar T y ordena los numeradores. En j=7 ya hay un par a distancia mínima. En j=17 las 65536 palabras terminadas en uno dan 36397 grupos de clase y peso, con 9103 diferencias consecutivas iguales a 2·3ʳ.
