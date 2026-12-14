# Cuatro proporciones de impares que bastarían para Collatz

[Reducción en Lean](CuatroNiveles.lean) · [Un solo par](UN_PAR_DE_ROZIER.md) · [Frecuencia](FRECUENCIA_NUCLEO.md)

Sobre enteros positivos usamos T(x)=x/2 si x es par y T(x)=(3x+1)/2 en caso contrario, incluso después de visitar 1. Sea s(j,n) el número de impares entre las entradas de índices 0,…,j−1 desde n. Todas las longitudes están en pasos de T. No se presupone ninguna distribución de paridades.

[Rozier 2017, hipótesis 2.2 y 2.3 y lema 3.1](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf) propone, para una constante C≥0, j≥2 y q=s(j,n),

    n ≥ 2^[j(1−H(q/j))] / j^C,

donde H es la entropía binaria con H(0)=H(1)=0. El lema usa un mínimo de una órbita que no llega a 1 y una frecuencia de impares separada de 1/2. La hipótesis completa daría una contradicción al dejar crecer j. Si se usa la frecuencia log₃ 2 como umbral, el coeficiente de log₂ n es aproximadamente 20 y hay una corrección por C log₂ j. Para una concatenación hay que justificar la frecuencia total, incluidos los cambios de patrón.

[Mejora a tres proporciones](TRES_NIVELES.md) mediante pasos impares inversos. El argumento de cuatro conserva la ventaja de que sólo antepone divisiones.

## Reducción

**Basta la cota anterior con C común en los cuatro niveles de la tabla para todo entero k≥1.** Cada fila pide un mínimo entre todos los orígenes positivos con exactamente ese peso. No se restringe el origen a los que imitan un ciclo particular.

| j | q | Longitud inferior | Máximo de divisiones añadidas | Exponente garantizado antes de dividir por j^C |
|---:|---:|---:|---:|---:|
| 366k | 228k | 351k | 15k | 16k |
| 351k | 228k | 329k | 22k | 23k |
| 329k | 228k | 294k | 35k | 36k |
| 294k | 228k | 228k | 66k | 67k |

Para j=uk y q=228k, elevar 2 al exponente de entropía da exactamente

    [2^u · 228^228 · (u−228)^(u−228) / u^u]^k.

Si vk es la longitud inferior, la base es ≥2^(u−v+1). Las cuatro desigualdades se comprueban en el núcleo de Lean con enteros en `margenes`. Se puede redondear C hacia arriba.

**Criterio más débil.** Para cada A positivo y todo K basta que haya un mismo k≥K en el que cada mínimo supere A·2^((u−v)k) en su fila. Llamemos a esto el criterio de los cuatro mínimos.

Si x≤A tuviera al menos 228k impares al llegar a la longitud 366k, existiría r entre 228k y 366k con exactamente 228k impares, pues la cuenta sólo suma cero o uno. Elegimos una fila con vk≤r≤uk. El origen y=2^(uk−r)x antepone uk−r divisiones sin cambiar el peso. Entonces

    s(uk,y)=228k,     y ≤ A·2^((u−v)k).

Esto contradice el mínimo. Por tanto s(366k,x)<228k simultáneamente para todos los positivos x≤A.

Si x no llegara a 1, [FrecuenciaRama.alto](FrecuenciaRama.lean) daría

    5·366k < 8s(366k,x) + 5(⌊log₂ x⌋+1).

Es imposible al tomar A=x y K=⌊log₂ x⌋+1, pues 5·366−8·228=6. Finalmente, las cotas de la tabla implican el criterio eligiendo k con A(366k)^C<2^k. En `exponente` sirve k=2^m con m=K+A+9+2C. Todas estas implicaciones, incluida la última, están en [desde_lbh](CuatroNiveles.lean) con Lean 4.32.2.

## Alcance

Es una condición suficiente. Ninguna de las cuatro cotas infinitas se ha probado. En la primera fila, incluso para k=1, recorrer los 2^366 residuos sería inviable. El control [de clases pequeñas](control_rozier.py) prueba la implementación y no alcanza esa fila. El caso q=j−1 tampoco la alcanza.

La elección de cuatro se explica por el coste de anteponer divisiones. Si se usa siempre el mismo peso Q y longitudes uQ con u>1, el siguiente extremo vQ debe satisfacer v>f(u)=u log₂ u−(u−1) log₂(u−1) para ganar margen exponencial con esta cuenta. La función crece. Incluso partiendo de u≥8/5 se tiene f(8/5)>38/25, f(38/25)>69/50 y f(69/50)>1. Cada comparación se reduce a elevar enteros a potencias tras eliminar denominadores. Tres intervalos así no alcanzan el extremo Q. Esta observación sólo trata este modo de cubrir el intervalo con un peso común.

La siguiente pregunta es si un argumento aritmético puede excluir orígenes bajos en estos niveles de densidad intermedia. La fórmula inversa de [Rozier 2019, teorema 1](https://arxiv.org/pdf/1805.00133#page=4) permite expresar el obstáculo con las posiciones pares. Si son k₀<…<kₑ₋₁, entonces

    n ≡ −1 − Σ 2^kᵢ · 3^(−(kᵢ−i))  (mod 2^j).

La inversión es modular. En la primera fila hay 138k sumandos. Las cancelaciones entre ellos son el problema que falta resolver.

## Antecedente de la comparación con el triple

Para la relación de compartir una órbita futura, [Burson, teorema 3.1](https://arxiv.org/pdf/1906.10566#page=6) considera n∼3n+2 para impares con el mapa clásico. Para n impar equivale a comparar 3n+1 con su vecino derecho. La comparación [del Ratón](EscalaTres.lean) con 3n usa el vecino izquierdo. Se cita como antecedente sin atribuir prioridad al enunciado local.
