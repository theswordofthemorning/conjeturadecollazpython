# Camaleonas · Cuántos tramos exige el peso

[Frente de imitaciones](CAMALEONAS.md) · [Todos los costes](ESPECTRO_CAMALEONAS.md) · [Borde superior de las primeras bajadas](TAMANO_CAMALEONAS.md) · [Tres proporciones](TRES_NIVELES.md) · [Control independiente](control_cuenta_camaleonas.py) · [Resultados](evidencia_cuenta_camaleonas.txt)

**En cualquier recorrido que termina a la altura de partida o por debajo, hacen falta más de j/352 tramos para copiar j>0 pasos.** El entero 352 es óptimo, incluso si sólo se consideran primeras bajadas. Esta restricción vale aunque el número de tramos crezca. Para un ciclo positivo también vale al recorrer una vuelta desde cualquier sitio.

Se usa T(x)=x/2 para x par y (3x+1)/2 para x impar sobre los enteros, sin detenerse en 1. El origen x es positivo. Las entradas de índices 0,…,j−1 tienen q impares y e=j−q pares. Un tramo no vacío copia las paridades de una fase cualquiera de −1, −5 o −17. Se permite reiniciar el mismo ciclo en otra fase. Se cuentan tramos, de modo que m tramos tienen m−1 cortes interiores. No se elige una distribución.

## Capacidad exacta

Definamos

    F(q) = 4⌊q/7⌋ + ⌊(q mod 7)/3⌋.

Para m≥2, **existe algún origen positivo coprimo con 3 con q impares y e pares cubiertos por a lo sumo m tramos si y sólo si**

    e ≤ 3m + F(q).

La necesidad vale para todo origen y también para m=1. La suficiencia para un solo tramo puede fallar. Por ejemplo, 378 impares y 191 pares necesitan dos tramos. El caso j=0 se admite con la lista vacía.

La distinción entre un origen dado y alguno con el mismo peso es importante. En 70 pasos desde 27 hay 41 impares y 29 pares. Como F(41)=22, por el peso sólo hacen falta tres tramos. El origen 29·2^65−82 los alcanza copiando 65 pasos desde −82 y después tres y dos ceros desde −136. Sumar 2^70 da un origen coprimo con 3 con la misma palabra. **El propio 27 requiere 17 tramos**, según el [cálculo por todos los cortes](evidencia_cambios_fantasma.txt).

### Necesidad

Las quince fases tienen períodos 1, 3 y 11. Para cada una basta comprobar la desigualdad e≤3+F(q) en los prefijos de longitud menor que 7, 21 y 11 respectivamente. Cada paquete completo añade (q,e) igual a (7,0), (14,7) o (7,4). F crece en 4, 8 y 4 respectivamente. Además F(q)+F(r)≤F(q+r), por partición en restos módulo 7. Se suman las desigualdades entre tramos. [CuentaCamaleonas.lean](CuentaCamaleonas.lean) comprueba los casos y la inducción.

### Construcción

Escribir q=7a+r con 0≤r≤6. Una sola fase alcanza B=3+4a+[r≥3] pares junto con q impares. Se dan a vueltas desde −136 si r<3 y desde −82 en otro caso. En el primer caso se completan tres ceros y r unos. En el segundo se toma el prefijo 0111000 seguido de r−3 unos.

- Para e≤B se recorta ese recorrido al llegar al número de pares pedido y se añaden los impares restantes desde −1.
- Para B<e≤B+3 se añaden los ceros restantes desde −136.
- Si r=6 y e=B+4 se reparten los impares en q−3 y 3. Dos tramos desde −82 dan los pares pedidos.

Éstos son todos los casos con dos tramos. Cada tramo adicional permite añadir hasta tres ceros. Véase [ArmarCamaleonas.lean](ArmarCamaleonas.lean).

Para realizar el guion se prueba hacia atrás que toda palabra de j bits tiene una progresión positiva de paso 2^j que la sigue. Para anteponer un cero se duplica la progresión. Para un uno se elige dentro de ella una subprogresión con valores y≡2 módulo 3 y paso triplicado, y se pasa a (2y−1)/3. Al terminar se puede elegir un origen arbitrariamente grande coprimo con 3. [RealizarCamaleonas.lean](RealizarCamaleonas.lean) demuestra la equivalencia completa.

## Qué ocurre en las tres proporciones

Para k≥1 se minimiza el número de tramos sobre todos los orígenes coprimos con 3, sin tope de tamaño. [NivelesCamaleonas.lean](NivelesCamaleonas.lean) prueba los tres mínimos.

| Pasos j | Impares q | Mínimo |
|---:|---:|---:|
| 654k | 412k | ⌈(242k−F(412k))/3⌉ |
| 569k | 378k | 2 |
| 449k | 330k | 2 |

En las últimas dos filas, una sola fase sería o todo impares, o tendría |3q−2j|≤2 para el ciclo de −5, o satisfaría 11q≤7j+21 para el de −17. Las tres posibilidades fallan. En la primera fila 21m≥46k y hay igualdad para k múltiplo de 21. Por ejemplo, k=21 exige al menos 46 tramos y se pueden alcanzar.

Los testigos de esa tabla pueden ser enormes. En las dos últimas filas, el [precio de las imitaciones con R fijo](PRECIO_DE_LAS_IMITACIONES.md) implica que cualquier familia con orígenes de tamaño a lo sumo 2^(αj) para α<1 fijo necesita un número de tramos que tiende a infinito. La primera fila exige crecimiento lineal aun sin limitar el tamaño. Falta controlar los orígenes pequeños cuando hay muchos tramos.

## La constante de descenso

Como 7F(q)≤4q, se tiene 7j≤11q+21m. Si x es impar se puede retirar el primer bit, de contribución −4 a 7j−11q. Queda 7j+4≤11q+21m. Por otra parte 3^q x≤2^j T^j(x). Si j>0 y T^j(x)≤x, entonces q/j≤log₃2 y

    j/m ≤ 21/(7−11 log₃2) = 351,330895… < 352.

La comparación entera es 2^3872<3^2443. [CuentaCamaleonas.lean](CuentaCamaleonas.lean) demuestra la cota estricta. [RetornoCamaleonas.lean](RetornoCamaleonas.lean) añade la mejora para salida impar. También prueba que, cuando 3^q<2^j y se cumple la condición de capacidad para m≥2, hay orígenes arbitrariamente grandes que bajan al final. Basta elegir un origen de la progresión mayor que 3^j y usar 2^j T^j(x)≤3^q x+3^j. Para j=3861, q=2436 y m=11 se alcanza j/m=351. Este último argumento permite bajadas previas.

### Primeras bajadas y constante óptima

La siguiente construcción tiene prueba escrita. Para a≥1 tomar

    q=7a,    j=⌊q log₂3⌋+1,    L=j−11a>0,
    v=(17·3^(−q) mod 2^L)+17·2^L,    x=2^(11a)v−17.

La potencia negativa denota la inversa modular y se usa el resto no negativo. Los primeros 11a pasos imitan a −17 porque 2^(11a) divide a x+17. Las entradas de una vuelta son 11110111000. En cada prefijo no vacío de la vuelta 3^(número de unos)>2^(longitud). Por tanto todos esos sitios posteriores superan a x. Después de las vueltas se obtiene 3^q v−17, divisible por 2^L, de modo que siguen L divisiones. El penúltimo sitio supera a x pues 3^q>2^(j−1). El último es menor porque (2^j−3^q)v>17(2^L−1). Es la primera bajada.

El mínimo de tramos es exactamente m=1+⌈L/3⌉. Sólo −17 coincide en los once pasos iniciales y esa fase falla al empezar las divisiones. Ningún primer tramo alcanza la cola de ceros. Cada tramo posterior cubre a lo sumo tres de esos ceros y se consiguen tres desde −136. Al hacer crecer a, j/m tiende a 21/(7−11 log₃2). La cota real es óptima como supremo, incluso para primeras bajadas.

Con a=50000 se obtiene j=554737, q=350000, L=4737 y m=1580. Así j−351m=157. Aquí la mejora de salida impar también excluye m−1. El [control con enteros](control_cuenta_camaleonas.py) comprueba la vuelta completa, la congruencia, el penúltimo sitio y la bajada. La demostración de optimalidad para primeras bajadas aún no está en Lean.

## Reproducción y límites

El [control](comprobar_clases.sh) compila los cinco módulos y consulta sus axiomas. La [comprobación independiente](evidencia_cuenta_camaleonas.txt) suma los conjuntos finitos de pesos de las quince fases y contrasta las 181181 combinaciones de 0≤j≤180, 0≤q≤j y 2≤m≤12. También comprueba los 32767 representantes de 0≤j≤14. Estas pruebas y la fórmula de capacidad son independientes de abc y Evertse. No establecen que cada origen llegue a bajar.
