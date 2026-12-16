# Ratón y Leonas · La barrera de dar un quinto más de plazo

15 de diciembre de 2026 · [El umbral suficiente](ESCALAS.md) · [El reloj de Cigarras](../revision20261210/RELOJ_DE_DISCORDANCIAS.md) · [Control](control_quinto.py)

**Conceder un 20 % más que el número h de bits libres sigue dejando demasiados pares sin comprobar para el criterio O(N^0,84).** El obstáculo afecta incluso a la reunión física con dos relojes independientes. Se trata de una limitación del plazo. No implica que un solo par siga separado para siempre.

Para h entero positivo recorrer los 2ʰ enteros k de [2ʰ,2^(h+1)). Poner x=9k+8, y=9x+2 y H=⌊6h/5⌋. Se usa T(n)=n/2 en pares, (3n+1)/2 en impares y se sigue tras el 1. Hay una constante c>0 tal que para todo h suficientemente grande, al menos

    c · 2^(0,847h)

de esos k satisfacen Tⁱ(x)≠Tʲ(y) para **todos** los 0≤i,j≤H. En esta franja el índice q=12k+11 del [criterio acumulado](ESCALAS.md) tiene tamaño comparable con 2ʰ. Por tanto esos pendientes superan cualquier K·N^0,84 si se toma N en el extremo de la franja y h es grande. La prueba de los dos relojes usa una estimación publicada de formas lineales. La obstrucción por pesos es interna.

## 1. Un solo origen y dos paridades

Escribir wⱼ(z) para el número de entradas impares antes del paso j, excluyendo la posición final. Definir

    Iⱼ = 2 + wⱼ(y) − wⱼ(x).

Hasta que I llegue a cero se tiene Tʲ(y)=3^I Tʲ(x)+d con d entero, inicialmente 2. Después de fijar los j bits bajos de k, el siguiente bit invierte ambas paridades, porque las pendientes son 9·3^w y 81·3^w' en el parámetro libre. Hay dos opciones, no cuatro. Los bits bajos de k son uniformes hasta h. Para estudiar una parada se pueden prolongar con bits justos auxiliares. Ningún paso posterior a h de la órbita real se modela con esos bits.

Si d es par, las paridades coinciden. Si d es impar, I cambia en +1 o −1. A la salida de un nivel i>0 los dos aditivos posibles son

    u=(3d+1)/2   al subir,       v=(d−3^(i−1))/2   al bajar.

Se va a construir un conjunto grande en el que I permanece positivo hasta h y termina **por encima de h/5**. Así seguirá positivo hasta H porque en cada paso se pierde como máximo una unidad.

## 2. Cuánto tarda una subida forzada por un cambio de ley

Poner M=⌊2001h/10000⌋. Mientras 0<I<M elegir la rama que sube con probabilidad p=15/16 en los cambios de nivel y la que baja con t=1/16. Mantener justas las decisiones de paridad común. A partir de la primera llegada a 0 o M volver a la ley justa. Denotar por ν los cambios de nivel hasta la salida y por τ los pasos físicos empleados, incluida la salida. En el reloj de los cambios el paseo tiene deriva p−t=7/8 y parte de 2.

Por [la cuenta de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md#el-reloj-hasta-el-próximo-nivel-cero), la espera media al entrar en i es a lo sumo Lᵢ=2+v₂(3ⁱ−1). Se mantienen sus hipótesis porque los pasos comunes siguen siendo justos. En efecto, si v₂(d) está por debajo de e=v₂(3ⁱ−1), baja de uno en uno hasta cero. Si está por encima o igual, incluida d=0, se tarda en media dos pasos en bajar a e−1 y luego e−1 pasos más hasta una discordancia, seguida de su paso de salida. Se tiene Lᵢ=3 en impares y Lᵢ=4+v₂(i) en pares por factorización de diferencias de cuadrados.

Es importante ahorrar parte de ese coste al condicionar la espera siguiente **antes** de elegir el signo. La relación u−3v=(1+3ⁱ)/2 da dos posibilidades.

- Para i par, u y v tienen paridades opuestas. Una de las dos esperas siguientes es de un paso en vez de los tres presupuestados. Su probabilidad es al menos t.
- Para i impar, u−3v≡2 módulo 4. Uno de los dos no es divisible por 4 y su espera es a lo sumo dos, frente a una cota de al menos cinco en el nivel par siguiente. Su probabilidad es al menos t.

En un extremo se cuenta espera cero y se permite el presupuesto ficticio L₀=5. Por tanto, si J₀=2,…,J_ν es el paseo observado sólo en las discordancias y aᵢ vale 2 en pares y 3 en impares,

    Eτ ≤ L₂ + E Σ_{r<ν} (L_{J_{r+1}} − t a_{J_r})
       = E Σ_{r<ν} (L_{J_r} − t a_{J_r}) + E L_{J_ν}.

La primera desigualdad suma las esperas condicionales, incluyendo la espera cero tras la salida. La visita esperada a cada nivel interior es a lo sumo 1/(p−t). En efecto después de cada visita, con probabilidad al menos p(1−t/p) se sube y ya no se vuelve. La probabilidad de regresar desde un nivel más arriba en el paseo sin borde superior es t/p, por la ruina del jugador, o resolviendo la ecuación de dos bordes y mandando el superior a infinito. Por la misma fórmula la probabilidad de salir por cero partiendo de 2 es a lo sumo (t/p)².

Sumando v₂(i) en los pares menores que M se obtiene a lo sumo M por las cuentas de múltiplos de 2ʲ. En consecuencia

    Eτ ≤ (9/2 − 5/32) M/(7/8) + O(log M).

Por Markov, la probabilidad de llegar a M antes que a cero y en a lo sumo h pasos tiene límite inferior al menos

    1 − (139/32)(8/7)(2001/10000) − 1/225 = 5549/2520000 > 1/500.

## 3. Volver al recuento uniforme

Para salir por M con menos de 228h/1000 cambios, el paseo de deriva 7/8 tendría que superar su media por una cantidad lineal en h en algún prefijo, pues (7/8)·0,228<0,2001. La probabilidad tiende a cero. Por ejemplo, prolongar los signos sesgados de forma independiente y aplicar la desigualdad maximal de segundo momento a sus sumas centradas. Después de la salida por M, los pasos físicos que queden hasta h tienen incrementos justos o nulos, con segundo momento condicional a lo sumo 1. Aplicando la misma desigualdad, la probabilidad de perder en algún prefijo más de h/20000 unidades tiende a cero. En ambos usos basta parar la suma centrada al primer exceso en valor absoluto. Su segundo momento hasta h es a lo sumo h por ortogonalidad, luego la probabilidad de rebasar ch es a lo sumo 1/(c²h).

Queda una fracción positiva bajo la ley auxiliar con salida por M en τ≤h, ν≥0,228h, I siempre positivo hasta h e Iₕ>h/5. Para una palabra de h bits de este conjunto hubo (ν+M−2)/2 subidas antes de la salida. El cociente de su probabilidad auxiliar entre la uniforme es

    15^((ν+M−2)/2) / 8^ν.

No se paga por los pasos comunes ni por los posteriores a la salida. Como 15^100<2^391, el logaritmo en base dos del cociente es a lo sumo

    (391/200)(ν+M) − 3ν
    ≤ [(391/200)(0,228+0,2001) − 3·0,228]h < 0,153h.

En el recuento uniforme hay por tanto al menos c₁·2^(0,847h) palabras con la propiedad buscada, para cierta c₁>0 y todo h suficientemente grande. Cada palabra representa un k distinto en la franja. La continuación real, cualquiera que sea, preserva I>0 hasta H.

## 4. Permitir que los relojes sean distintos

Descartar las entradas con wₕ(x)<h/4 o wₕ(y)<h/4. Cada trayectoria por separado recorre todas las palabras binarias, luego el total descartado es a lo sumo 2·2^(5h/6). En efecto, multiplicar las cuentas binomiales por (1/3)^w y usar 3^(h/4)(4/3)^h=2^((2−(3/4)log₂3)h), de exponente menor que 5/6 por 2^14<3^9. La pérdida es despreciable frente a la cota anterior.

Para z=x o y, al desarrollar exactamente la órbita,

    Tⁱ(z) = 3^wᵢ(z) · 2^(−i) (z + Cᵢ(z)),
    Cᵢ(z) = Σ_{0≤r<i, Tʳ(z) impar} 2ʳ / 3^wᵣ₊₁(z).

Para todo i≤H, Cᵢ(z)/z es exponencialmente pequeño en h. Antes de 9h/10, cada término dividido por z es ≤2^(−h/10). Desde 9h/10 se han acumulado al menos 3h/20 impares por la cota en h, así que cada término relativo es ≤(2^(1/5)/3^(3/20))^h. La base es menor que uno por 16<27. Sólo hay O(h) términos.

Si Tⁱ(x)=Tʲ(y), como y=9x+2, esto obligaría a que

    |(i−j) ln 2 − (wᵢ(x)−2−wⱼ(y)) ln 3|

fuera exponencialmente pequeño. Si el coeficiente de ln 3 es no nulo, su valor absoluto k es a lo sumo H+2. Tras cambiar ambos signos si es preciso, la forma tiene módulo mayor que 1/(484 k^13,3) por [Simons y de Weger, en la prueba del lema 2.2 de Lagarias](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10). Para h suficientemente grande esto es incompatible. Si ese coeficiente es cero, necesariamente i=j, pero en todo instante simultáneo Iᵢ>0. Se descarta así cualquier tipo de encuentro hasta H.

## 5. Control y decisión

[PlazoQuinto.lean](PlazoQuinto.lean) verifica los restos de los dos aditivos, el ahorro local, las desigualdades numéricas de probabilidad y exponente y la persistencia del desfase en el tramo extra. Las esperas condicionales, el cambio de ley, el descarte asintótico y la aplicación de la cota externa son pruebas escritas.

El [control independiente](control_quinto.py) genera las dos órbitas y compara sus conjuntos completos de valores. Aparte reconstruye cada nivel vivo por su aditivo y los bits de la rama izquierda. Incluye alturas justo antes y después de cambiar el redondeo. En los [censos](evidencia_quinto.txt) «margen» requiere I positivo hasta h e Iₕ>h/5. La columna «atípicos» sólo cuenta los descartados dentro de ese margen. La última pareja de columnas comprueba si hubo un encuentro físico a pesar del margen.

    python3 -B control_quinto.py --alturas 1 2 4 5 6 9 10 11 14 15 16 19 20 --cruce cruce_plazo_quinto_20261215.jsonl
    lean PlazoQuinto.lean

No se conoce aquí el umbral de h de la prueba asintótica. El resultado descarta intentar alcanzar la cota suficiente únicamente esperando encuentros directos hasta ese plazo. Sigue abierta la posibilidad de aprovechar fechas más largas en los orígenes difíciles, otras identidades o una inducción que dé reuniones sin esperar a observarlas.
