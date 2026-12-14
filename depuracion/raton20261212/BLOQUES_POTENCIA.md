# Un bloque justo después de una potencia de dos

[Frecuencias](FRECUENCIA_NUCLEO.md) · [Extensiones](EXTENSIONES.md) · [Equivalencias](BloquesPotencia.lean) · [Control](control_potencias.py) · [Resultados](evidencia_potencias.txt)

## Un solo test por longitud

En T se divide al par por dos y se lleva al impar a (3x+1)/2, sin detener el mapa en 1. Sea b≥1. Se elige una sola altura entera h≥128, se pone k=⌊log₂ h⌋ y se exige que **todos los miembros del bloque estén en el mismo sitio al paso h+k**. El índice i recorre 1,…,b. No se incluye i=0.

| Lo que se quiere certificar | Entradas del test | Restricción adicional |
|---|---|---|
| Los positivos hasta b llegan a 1 | 2^h+i | h≥b |
| Los Mersenne de exponentes 1,…,b llegan a 1 | Z(2^(h−2)+i), con Z(j)=3^j−1 | ninguna |

En cada fila, **la afirmación de la izquierda equivale a la existencia de una altura que pasa el test**. Es una equivalencia para cada b por separado. El segundo reloj parte de la cima inicial Z(j)=T^j(2^j−1), de modo que se añaden j pasos si se empieza en el Mersenne alto.

Si hay éxito, cada i de la primera fila llega a 1 en a lo sumo 13k+11 pasos. En la segunda, cada Z(i) llega en a lo sumo 8k+10 pasos, luego cada 2^i−1 en a lo sumo i+8k+10. En particular **3b≤16k+22** en esta fila. El valor donde se juntan las entradas altas puede ser enorme y se desconoce su futuro. El certificado utiliza el tamaño y el tiempo del encuentro.

Pedir las alturas para todo b equivale respectivamente a Collatz y a la llegada universal de los Mersenne. En particular, para Mersenne queda una pregunta sobre bloques de exponentes consecutivos inmediatamente posteriores a una potencia de dos. Las alturas conocidas se construyen usando las llegadas de los centros pequeños. Sigue abierto obtener longitudes sin cota sin esa hipótesis.

## Por qué basta una altura

Sea sₕ(x) el número de impares en las primeras h entradas de T desde x. Si x>0 y se corta en m al llegar por primera vez a 1 o al agotar h pasos, lo que ocurra antes, se cumple

    2^(5m) ≤ 2^(8sₘ(x)+2) x^5.                                  (1)

Por encima de 32 se encadenan las [quintas potencias](FrecuenciaRama.lean) sin el sumando 2 del exponente. En la primera entrada en 1,…,32 se comprueba el trozo restante por tabla hasta la primera visita a 1, a lo sumo 70 pasos. Ese único trozo cuesta el factor cuatro. [PlazoPotencia](PlazoPotencia.lean) comprueba las tablas y demuestra la existencia de un corte con (1).

Si x^5≤2^d y 8sₕ(x)+d+2≤4h+L con L<h, necesariamente m<h por (1). Como sₕ(x)=sₘ(x)+⌈(h−m)/2⌉ desde la visita a 1, resulta 5m≤8sₘ(x)+d+2≤4m+L. Así **m≤L**.

Considere dos entradas x+2^h 3^p w e y+2^h 3^q w, con w entero positivo. Si T^h(x)≤2, p+sₕ(x)≥1 y coinciden al paso h+k, entonces

    q+sₕ(y) ≤ k+p+sₕ(x).                                        (2)

En efecto, al paso h las traslaciones son 3^(p+sₕ(x)) w y 3^(q+sₕ(y)) w. El primer sitio más uno es estrictamente menor que tres veces su traslación. Si se reúnen tras k pasos, el segundo sitio más uno es a lo sumo 3^k veces el primero más uno, pues (u+1)≤2(T(u)+1)≤3(u+1). Basta comparar exponentes enteros. Para h≥128 se cumple 13k+36<h por inducción en k desde k=7.

* En la primera fila use x=1, y=i, p=q=0 y w=1. Por (2) y sₕ(1)=⌈h/2⌉, se tiene 8sₕ(i)≤4h+8k+4. Como i≤h<2^(k+1), sirven d=5(k+1) y L=13k+11.
* En la segunda use x=Z(1)=2, y=Z(i), p=1, q=i y w=W(h)=(9^(2^(h−3))−1)/2^h. Este entero es impar y positivo. Se tiene Z(2^(h−2)+i)=Z(i)+2^h 3^i W(h). Por (2) y sₕ(2)=⌊h/2⌋, resulta 8(sₕ(Z(i))+i)≤4h+8k+8. Como 3^5≤2^8, sirven d=8i y L=8k+10, independientemente de i. Si Z(b) llega en m pasos, 3^b=Z(b)+1≤2^(m+1). De 2^3≤3² sale 3b≤2m+2.

[LongitudPotencia](LongitudPotencia.lean) demuestra las cotas. El [certificado anterior](CertificadoPotencia.lean) con plazo h+71 basta para las equivalencias.

## Por qué la llegada de los centros da bloques

Escriba las entradas como xᵢ+2^h 3^pᵢ w(h). En la primera fila xᵢ=i, pᵢ=0 y w(h)=1. En la segunda xᵢ=Z(i), pᵢ=i y w(h)=W(h). Suponga que todos los xᵢ alcanzaron 1 hasta una fecha H. Avanzar cuatro pasos desde entonces conserva cada sitio y añade dos impares. Para h=H+4j los sitios del bloque al cabo de h son

    aᵢ + 3^qᵢ V,    aᵢ=T^H(xᵢ),    qᵢ=s_H(xᵢ)+pᵢ,    V=9^j w(h).

Para cualquier familia finita de pares (aᵢ,qᵢ) se puede fijar V en una misma clase módulo 2^(m+3) que reúna a todos en m+3 pasos. Se empieza prescribiendo V módulo 8, con resto 1 o 5 según la fila. Al añadir un sitio, se recorren los bits ya fijados y se aplica [dirigir](DirigirOnce.lean) a dos expresiones afines en los bits restantes. Sus pendientes son potencias de tres y el término independiente es finito. Al refinar la clase se conservan todas las reuniones ya logradas.

Se tiene W(h)≡5 módulo 8 desde h=4. Al pasar de h a h+1 se añade 2^(h−1)W(h)^2. Por tanto w(h) es fijo módulo 2^(m+3) para h≥m+4. Las potencias de nueve recorren cada residuo 1 módulo 8 a esa precisión y permiten elegir j. Se obtiene toda una progresión de alturas de paso 4·2^m con coste adicional m+3. Al crecer h ese coste cabe en k. [VerticePotencia](VerticePotencia.lean) y [BloquesPotencia](BloquesPotencia.lean) certifican las dos construcciones sin cota uniforme para H o m en b.

## Cuántas alturas funcionan

**Prueba escrita con constantes absolutas.** Tome k≥8 y la ley uniforme sobre las 2^k alturas de 2^k a 2^(k+1)−1. Cuente h<b en la primera fila como fallo. Si falla alguna llegada baja, todas las alturas fallan. En caso contrario sean τᵢ la primera visita a 1 desde xᵢ y R=máx τᵢ. En Mersenne R se mide desde las cimas. Para b≥2 en la primera fila y b≥3 en la segunda se tiene

    fracción de fallos = Θ(mín(1, R/√k)).

Cuando R/√k crece sin cota, la fracción tiende a uno. El **primer k≥8 con éxito en al menos la mitad de las alturas** tiene orden R². Para b=1 siempre hay éxito. Para b=2 en Mersenne los sitios son u≡2 módulo 4 y 3u+2, que coinciden en dos pasos.

Para [conseguir una sola altura](REUNION_POTENCIAS.md) basta k de orden (R+1)^(4/3), incluso prescribiendo h módulo cuatro. Queda abierta la cota lineal para esa primera aparición.

### Períodos y separación de los pesos

Si R>13k+11 todas las alturas fallan por el certificado. En otro caso 2^k≥2(13k+11)≥2R. Para cada d=0,1,2,3 use H=2^k+d en la fórmula de V. Las 2^(k−2) alturas H+4j de la clase cubren dos períodos completos de V módulo 2^k, pues w(h) es fijo a esa precisión. V recorre dos veces los residuos 1 módulo 8 en la fila de enteros o 5 módulo 8 en la de Mersenne.

Escriba q₋=mín qᵢ y D=máx qᵢ−q₋. Cuando se multiplica la salida por 2^k el coeficiente de 3^q₋ V es 3^(qᵢ−q₋+sₖ), donde sₖ se mide en el tramo adicional. El resto está entre 0 y 3^k(aᵢ+1) estrictamente por arriba, por [margen](PlazoRama.lean). Como q₋≥(H−R)/2>k+1, la igualdad exige igualdad de los exponentes ajustados incluso con j=0. Con pesos ajustados iguales, la igualdad de sitios se conserva al sustituir V por cualquier representante positivo de su clase módulo 2^k. Se pueden contar las reuniones por residuos. En la primera fila se puede contar así la reunión física aun si después se descarta h por ser menor que b.

### Dispersión y tiempos de llegada

En cada clase qᵢ=pᵢ+s_τᵢ(xᵢ)+⌈(H−τᵢ)/2⌉. Aplicando (1) hasta τᵢ se obtiene τᵢ≤8(qᵢ−pᵢ)−4H+2+5 log₂ xᵢ.

* Enteros. Como q₁=⌈H/2⌉, resulta R≤8D+6+5 log₂ b. Para l=⌊log₂ b⌋, el índice 2^l tiene peso ⌈(H−l)/2⌉, luego l≤2D+1. Así R≤18D+16. Por la fórmula de los qᵢ también D≤R+1.
* Cimas. Como q₁=1+⌊H/2⌋ y 5 log₂ Z(i)≤8i, resulta R≤8D+10. Por 3^b≤2^(R+1) vale b≤R+1 y D≤2R+2.

### Las dos desigualdades

Para la cota superior complete la familia con los sitios a+3^q V para a=1,2 y todos los q entre q₋ y q₋+D. Compare los dos sitios de cada q y, para a=1, cada q con el siguiente. Hay 2D+1 comparaciones y su éxito simultáneo implica reunión. Con V libre, el primer sitio de cada comparación es uniforme en residuos. El segundo es ese sitio más uno o su triple menos dos, con diferencia de pesos 0 o 1 respectivamente. [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) da O(1/√k) por comparación. Condicionar a V módulo 8 cuesta a lo sumo un factor ocho. Por unión se obtiene O(R/√k). Si b>2^k en enteros, b≤2^R implica R>k y basta la cota trivial.

Para R≥140 los dos pesos extremos aún difieren en g≥D−3≥R/36 después de fijar los tres bits bajos. Cada disparidad de paridades cambia la diferencia en ±1 con igual probabilidad condicional. En n=k−3 pasos hay a lo sumo n cambios. La probabilidad de fallo es al menos la de evitar cero durante n cambios partiendo de g. Por reflexión es P(−g<Sₙ≤g), con Sₙ paseo simple simétrico desde cero. La masa binomial central da una cota inferior c mín(1,g/√n), sumando los niveles de la paridad correcta hasta mín(g,√n). Además, por Chebyshev la probabilidad de éxito es a lo sumo 36² n/R². Estas cotas valen en cada clase. Para el primer k con mayoría o empate dan k≥c′R² y la cota superior de fallos da k≤C′R². Para R<140 el mínimo k≥8 ya da la cota inferior del primer k, ajustando la constante.

Para completar la cota inferior de fallos con R<140, en la primera fila use i=1,2 y h múltiplo de cuatro. Al cabo de h los dos sitios son 1+z y 2+z con z=3^(h/2)≡1 módulo 8 y pesos iguales. En tres pasos sus cuentas difieren en uno, como se ve en 2 y 3. En la segunda fila use i=1,3 y h≡2 módulo 4. Tras h pasos los sitios son 2+z y 1+z, con z=3^(h/2+1)W(h)≡5 módulo 8 y pesos ajustados iguales. En tres pasos desde 7 y 6 la diferencia es uno. En ambos casos quedan k−3 bits uniformes. La [reflexión hasta el primer cero](BLOQUES_RAMA.md#cuenta-exacta-y-ley-utilizada) da al menos c/√k de fallos dentro de la clase elegida. No se usa independencia entre alturas.

## Dos alturas certificadas

| Fila | b | h | k | Pasos desde cada entrada alta |
|---|---:|---:|---:|---:|
| Enteros | 32 | 46 801 538 | 25 | 46 801 563 |
| Cimas de Mersenne | 10 | 654 286 | 19 | 654 305 |

[EjemplosPotencia](EjemplosPotencia.lean) usa H=130. Los residuos de V son 17052673 y 114229 respectivamente. Se verifica para todas las entradas el mismo sitio y el mismo exponente de tres tras 130+k pasos en el modelo reducido. La igualdad se traslada al parámetro real. Para W basta la recurrencia modular desde W(3)=1. No se afirma minimalidad.

El [control](control_potencias.py) busca el residuo a partir de los sitios en 130 y resuelve el exponente de nueve bit a bit. Comprueba los prefijos hasta la primera llegada y las dispersiones para b hasta 1024 en enteros y 128 en cimas. Coteja por dos recorridos las cuentas para k=7,8,9 y prueba directamente las coincidencias individuales ordinarias hasta h=192. [Evidencia](evidencia_potencias.txt) y [reproducción](comprobar_ocho.sh). Lean 4.32.2 certificó las equivalencias, el límite finito y los dos ejemplos sin sorryAx. El orden asintótico es escrito.
