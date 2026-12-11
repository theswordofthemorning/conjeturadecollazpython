# Vicuñas. Cuatro orígenes hasta 2x y ningún menor durante una ventana arbitraria

Fije H≥2 y D≥8. Hay infinitos enteros positivos x que llegan al 1 y para los cuales los únicos orígenes a≤2x que se reúnen con x, en pasos j≤H desde x y h≤D desde a, son

    x,     (4x−1)/3,     (3x+1)/2,     2x.

Ninguno es menor que x. El segundo pasa por 2x y después por x. El tercero ya es T(x) y el cuarto llega a x en un paso. En el mismo ejemplo, el menor visitante que pertenece a 3 mod 24 vale exactamente 64x+35 y se reúne con x en su segundo paso. Se usa el atajo T(n)=n/2 en pares y (3n+1)/2 en impares. Los dos relojes empiezan en cero.

**Un ejemplo pequeño es 367.** En los ocho primeros pasos de cada lado, sus únicos visitantes hasta 734 son 367, 489, 551 y 734. En el noveno paso 367 pisa 524, donde 349 llega en un paso. Después comparten 262, 131, 197 y todo lo que sigue. Es la primera baldosa de 367 visitada por un menor aun dejando correr a cada menor hasta cerrar su órbita. Ocurre un paso antes de que 367 baje de su valor inicial. El caso 6559 muestra el otro orden posible. Su primera baldosa visitada por un menor es 5254, en el paso 13, exactamente al descender. Ambos cotejos incluyen todos los enteros menores que el origen.

## Por qué la lista está completa

Use cualquiera de las dos progresiones racionales del [coste óptimo](OPTIMO_DE_LA_PROGRESION.md), incluido su umbral para x. Con el numerador r y el denominador q de la referencia, se examinan ahora todos los numeradores positivos menores que 2(r+q), sin exigir múltiplos de tres ni paridades iniciales. La exclusión de numeradores negativos de aquella prueba sigue valiendo para todos los orígenes. Cada corte al que puede llegar un numerador conserva la pendiente R y la constante de origen. En una trayectoria positiva periódica la pendiente inversa de la vuelta es mayor que uno. Para enumerar **todos** los costes ≤2 hay que incluir sus repeticiones mientras sigan dentro del presupuesto. En los candidatos de estas dos referencias ningún corte pertenece a un ciclo.

Para h≥j sólo se obtienen las pendientes 1, 4/3 y 2. En el mismo orden, sus numeradores de origen son r, (4r−q)/3 y 2r. En la primera referencia hay apenas tres caminos de partida que alcanzan algún corte, entre 1 488 573 numeradores posibles. También hay tres en la segunda, entre 1 591 915. Sustituir en la fórmula afín da x, (4x−1)/3 y 2x. Para h<j, una pendiente R=(3/2)^(j−h)3ᵛ≤2 sólo admite j=h+1 y v=0. Todos los pasos de ese tramo son impares, por lo que su único origen es T(x). Las pendientes mayores en h<j valen al menos 9/4. La desigualdad física a≥Rx−(2ʰ−1)/3 las excluye bajo el umbral indicado. Para h≥j rige la separación de pendientes probada en la ficha del coste. El [cotejo completo](evidencia_coste_racional.txt) incluye una reconstrucción independiente del árbol positivo en dos ventanas concretas de referencia que coinciden para H=4, D=10.

## Se pueden elegir números que sabemos que llegan al 1

Ponga B=H+3 y C=D+1. Construiremos x=2ᴮu−1 con u=(2ᵏ+1)/3ᴮ. Basta elegir

    2ᵏ ≡ 3ᴮ(r+q)/(q·2ᴮ) − 1   mod 3^(B+C).

La división indica inversa modular. El lado derecho es una unidad congruente con −1 módulo tres. Dos genera todas las unidades módulo 3ⁿ. En efecto, 4−1 tiene valoración tres igual a uno y elevar al cubo una potencia de 4 incrementa esa valoración exactamente en uno, por expansión del cubo. El orden de 4 módulo 3ⁿ es 3^(n−1) y el de 2 es su doble, pues 2≡−1 mod 3. Hay por tanto una clase completa de exponentes k impares. Se elige k tan grande como haga falta para superar el umbral de x.

Entonces u es entero positivo impar. La congruencia anterior da qx≡r mod 3ᶜ y la forma de x da x≡−1 mod 2ᴮ. Durante los primeros B pasos, Tᴮ(x)=3ᴮu−1=2ᵏ. Al cabo de otros k pasos llega al 1. Hacer crecer k por períodos produce infinitos enteros distintos con la misma ventana sin menores. [Lean](VicunasCosteRacional.lean) certifica la llegada en B+k pasos a partir de 3ᴮu=2ᵏ+1.

Cuando H=D=L se puede tomar el primer k suficientemente grande en su clase, con k=O(3^(2L)). Así se obtienen enteros x convergentes con L≥(log log x)/(2 log 3)−O(1). Esta cota sólo usa la construcción explícita. Para ejemplos de tamaño más moderado, el primer representante de la clase sobre el período está entre 24·6ᴸ y 48·6ᴸ y supera el umbral para ambas referencias desde L=8. En esa sucesión se tiene L≥log₆(x/48). Sabemos que la ventana vale para cada representante. Su llegada al 1 se comprueba por separado.

| L en ambos relojes | Bits del primer representante sobre el período, referencia 737902/6385 | Pasos de T hasta 1 |
|---:|---:|---:|
| 8 | 27 | 142 |
| 20 | 57 | 244 |
| 32 | 89 | 426 |
| 50 | 135 | 940 |
| 100 | 264 | 1762 |
| 250 | 652 | 3912 |
| 512 | 1329 | 8187 |
| 1000 | 2590 | 16 186 |
| 4096 | 10 594 | 65 736 |

Por ejemplo, x=67 991 551 alcanza el 1 en 142 pasos. Ningún menor coincide con él dentro de los ocho primeros pasos de ambos, incluido el paso cero. Para L=4096 se puede reproducir x sin copiar sus 10 594 bits mediante la misma fórmula modular. Los valores de la tabla son cálculos enteros exactos. La construcción con potencias de dos por su parte garantiza convergencia para cualquier L, incluido un plazo mayor que todos los de la tabla. El [programa](cotejar_ventanas_sin_menores.py) y su [salida](evidencia_ventanas_sin_menores.txt) separan las dos construcciones.

Como contraste independiente, los árboles inversos físicos de las ventanas L=8, 20 y 32 reúnen respectivamente 238, 16 612 y 802 301 enteros distintos. En cada árbol se recuperan los cuatro orígenes hasta 2x y el mínimo 64x+35 de la progresión.

Para una semilla positiva arbitraria queda abierta la existencia de una visita de un menor cuando se permiten relojes dependientes de x y sin cota previa. En la familia convergente construida esa visita sí existe, al menos en el 1.
