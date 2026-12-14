# La llegada a 1 y la prueba de un solo bit

[La progresión de 729](NUCLEO_POSITIVO.md) · [Bloques y excepciones](BLOQUES_RAMA.md) · [Código del control](control_bloques_rama.py) · [Ejemplos](evidencia_bloques_rama.txt)

## El criterio en una línea

Fije p≥1 y tome t=3^p(6k+1)+1 para k≥0. Se puede usar p=1, es decir, t=18k+4. Elimine los k para los que t y 729t se reúnen con ambos relojes a lo sumo 1+⌊log₄(k+1)⌋. En cada k que queda, pregunte lo siguiente.

**¿Para h arbitrariamente grande, se reúnen t+2^h y 729(t+2^h) con los dos relojes en [h,h+⌊h/10⌋]?**

Una respuesta afirmativa en cada k restante equivale a Collatz. Los relojes pueden ser distintos. Se puede sustituir la pregunta por la existencia, para cada t pendiente, de H,m≥0 tales que en todas las alturas h=H+4·2^m j, j≥0, haya igualdad al paso h+m+3 en ambos caminos. Las dos equivalencias están certificadas en [UnBitRama](UnBitRama.lean). Sigue abierta la afirmación que piden demostrar.

Si en lugar de t se toma M(A)=2^A−1 con A=2n+13, n≥13, y se conservan sólo los n de [FaltaM y Pendiente](BLOQUES_RAMA.md#qué-conjuntos-quedan-pendientes), la pregunta del intervalo equivale a que todos los Mersenne positivos lleguen a 1. Resolver esta versión ya daría la llegada de 27·2^A−88 para A≥8 por [cima88](PruebaMersenne.lean), pues T^A de este último es 3^(A−4)−1.

## Qué se conserva en las 404 clases

El mapa abreviado T divide por dos los pares y envía los impares a (3x+1)/2. L(x) significa que algún T^i(x) vale 1, admitiendo i=0. Un encuentro de órbitas implica L(x)↔L(y). La recíproca para dos órbitas que nunca lleguen a 1 no interviene.

El [certificado de descenso](NUCLEO_POSITIVO.md#por-qué-se-puede-descender) admite como relación entre dos números la equivalencia de llegada de sus partes libres de 3. [LlegadaNucleo](LlegadaNucleo.lean) conserva las mismas aristas y caminos. En la arista especial para n impar coprimo con 3 se usa L(n)↔L(729n), seguida de T(729n)=T(2187n+1). La tabla de 404 clases permite descender por inducción fuerte. Para un positivo cualquiera basta quitar los pares iniciales y avanzar una vez desde el impar, con lo que queda una unidad módulo 3.

Para cada t positivo coprimo con 3 existe una potencia de 2 que lo lleva a la fila fijada. Es el lema representante de [ElevarNucleo](ElevarNucleo.lean). Quitar el mismo factor binario de ambos miembros conserva L por separado. Por tanto basta L(t)↔L(729t) en una fila. El generador [control_nucleo.py](control_nucleo.py) produce además TablaLlegada.lean a partir de [los caminos originales](pasos_nucleo.txt). [FrecuenciaNucleo](FrecuenciaNucleo.lean) certifica el resultado y usa directamente el encuentro en los k retirados.

## Una separación lineal

El peso sₕ(x) es la cuenta de impares en las primeras h entradas, de x a T^(h−1)(x). Hay dos estimaciones para x≥1.

* Si L(x), existe c tal que |2sₕ(x)−h|≤c para todo h. Desde la llegada a 1 se alternan 1 y 2.
* Si falla L(x), todos los sitios son mayores que 32. Se verificaron los casos 1 a 32 a fecha 70. Para cada sitio u>32 se cumple 2^5 T(u)^5 ≤ 2^(8·(u mod 2)) u^5. En el caso impar se aplica 32(3u+1)≤97u y 97^5<256·32^5. El producto telescópico y la positividad del último sitio dan

      5h < 8sₕ(x) + 5(⌊log₂ x⌋+1).

En particular la frecuencia tiende a 1/2 si hay llegada y su límite inferior es al menos 5/8 si falla. Si llega x y falla y, entonces para cierta constante C que depende de la pareja,

    h + 8sₕ(x) < 8sₕ(y) + C     para todo h.

Por [FrecuenciaRama](FrecuenciaRama.lean), basta que 9sₕ(y)≤9sₕ(x)+h ocurra para h arbitrariamente grandes para transferir la llegada de x a y. En la fila de 729 se pueden pedir ambas desigualdades a la vez, es decir, 9|sₕ(t)−sₕ(729t)|≤h. En los Mersenne pendientes basta una sola dirección,

    9sₕ(M(A)) ≤ 9sₕ(729M(A)) + h.

En efecto por inducción se dispone de la llegada de M(A−14), que se encuentra con 729M(A) a tiempos 24 y 38 respectivamente. [FrecuenciaMersenne](FrecuenciaMersenne.lean) trata también los exponentes pequeños, los pares y las clases previamente eliminadas.

## Por qué un vecino sirve para el número original

Para x,c,w positivos defina V(x,c)=T^h(x+2^h c w) y B(x,c)=⌊log₂(x+1+c)⌋+1. La traslación exacta del prefijo da

    3^sₕ(x) w ≤ V(x,c)+1 ≤ 3^(sₕ(x)+B(x,c)) w.

En efecto T^h(x)+1≤3^sₕ(x)(x+1) por inducción. Si V(x,c) y V(y,d) se reúnen en i,j≤l pasos, las cotas u+1≤2^l(T^i(u)+1)≤3^l(u+1) implican

    sₕ(y) ≤ l + sₕ(x) + B(x,c).

Se intercambian los dos lados para la otra dirección. El tamaño de w se cancela, aunque cambie con h. Para l≤h/10 y h suficientemente grande ambas constantes caben bajo h/9−h/10. Se obtiene el criterio de frecuencia. Tomando c=1, d=729, y=729x, w=1 resulta el sentido suficiente del criterio inicial. Por la separación lineal, si llega exactamente uno de los dos originales, **todo** w≥1 requiere l≥h/8−O(1) después del prefijo. Este argumento exige i,j medidos desde la fecha h en ambas órbitas.

[VecinoRama](VecinoRama.lean) prueba además que si llegan x e y y c,d son potencias de 3, para cada h suficientemente grande se puede elegir una clase entera w=w₀+2^l z, z≥0, con 0≤w₀<2^l y reunión al paso h+l. El máximo l depende sólo de la pareja y los dos coeficientes. Al entrar ambos en {1,2} queda un desfase acotado g entre las cuentas ajustadas. El [constructor binario](DirigirOnce.lean) usa a lo sumo 16g+16 bits en ese estado.

## Por qué se puede fijar w=1

Supongamos que ambos originales llegaron a 1 antes o en h₀. Cada cuatro pasos posteriores sus sitios se repiten y los pesos suben dos. Al trasladar el prefijo,

    T^(h₀+4j)(x+2^(h₀+4j)c) = T^h₀(x+2^h₀ c·9^j).

Vale a la vez para (x,c)=(t,1) y (729t,729). Aplique [prolongar](PrefijoOnce.lean) a t+2^h₀ y su múltiplo, fijando h₀+3 bits. Se obtiene una clase de multiplicadores W=1+8(w+2^m v), v≥0, que da reunión al paso h₀+m+3. Las potencias de 9 recorren todos los residuos 1 módulo 8 en módulo 2^(m+3). Elija i con 9^i≡1+8w y luego j=i+2^m n. Se cumple la igualdad para h=h₀+4j con coste extra fijo m+3. Al crecer n se cumple también m+3≤h/10.

La primera hipótesis de esta construcción es esencial para el argumento. El desplazamiento de h en cuatro unidades funciona porque ya se conoce el ciclo de ambos. Para atacar la conjetura falta un mecanismo que produzca esas alturas sin suponer las llegadas utilizadas aquí.

## Frecuencia de los aciertos cuando ya hay llegada

Hay una consecuencia escrita más fuerte para cada pareja fija con ambas llegadas. Entre N alturas consecutivas, la cantidad de h que fallan la pregunta del intervalo es Oₜ(N/√log N), uniformemente en la altura inicial.

Separe las cuatro clases de h después de entrar ambos en el ciclo y tome un origen h₀ por clase. Al cabo de h, por la fórmula anterior, los sitios son a+3^u W y b+3^v W con W=9^j y a,b,u,v fijos por clase. En cada bloque de 2^m índices j, W recorre exactamente los 1 módulo 8 en módulo 2^(m+3). Con W sin restricción y uniforme, tras ordenar u≤v, el primer sitio es uniforme y el otro es 3^(v−u) veces el primero más b−3^(v−u)a. [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) acota por Oₜ(1/√m) la proporción sin coincidencia de sitio y cuenta ajustada a fecha m+3. Condicionar a W≡1 módulo 8 cuesta a lo sumo un factor ocho. Elegir m=⌊(log₂ N)/2⌋ deja O(√N) extremos de bloques y Oₜ(1+log N) alturas iniciales sin margen suficiente. Se concluye la cota. Tampoco se necesita independencia entre alturas.

En cambio, si llega sólo un original, la pregunta falla para toda altura suficientemente grande. Este contraste no clasifica por sí solo una pareja en que ambos fallen.

## Tres certificados de altura

Para cada fila de la tabla, en todas las alturas h=H+Pj con j≥0, el número x+2^h y su múltiplo por 729 se reúnen a fecha h+l. [EjemplosUnBit](EjemplosUnBit.lean) lo verifica con aritmética modular, sin construir el entero de altura gigantesca.

| x | H | P | l |
|---|---:|---:|---:|
| 1466 | 164 | 4096 | 13 |
| 2^120−1 | 979 | 2^34 | 35 |
| 27·2^120−88 | 73404902976035293297684795498840063 | 2^119 | 120 |

En la última fila a fecha 1059 ambos sitios son 2 y los pesos son 590 y 530. La diferencia ajustada es 54. Se dirige el multiplicador desde 1 módulo 8 y se resuelve el logaritmo de base 9 un bit por vez. La búsqueda directa del [control](evidencia_bloques_rama.txt) que exigía l≤90 y h≤4096 no encontró ejemplo en esa ventana. H y P son suficientes, sin pretensión de minimalidad. Estos ejemplos corresponden a centros concretos.

El tramo afectado de [comprobar_ocho.sh](comprobar_ocho.sh) regenera ambas tablas y compara las salidas del [control de bloques](control_bloques_rama.py). Lean 4.32.2 verificó las pruebas indicadas sin sorryAx. La cota de frecuencia por Cigarras es escrita. La construcción explícita para los tres centros está formalizada.
