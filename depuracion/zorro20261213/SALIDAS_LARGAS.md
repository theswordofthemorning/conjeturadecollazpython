# Ratón, Leonas y Cigarras · Cuántos quedan sin reunión tras salir de la racha

15 de diciembre de 2026 · [Tres sitios](TRES_SITIOS.md) · [Niveles](NIVELES_SIN_TOPE.md) · [Una salida concreta](CUARTO_SALIDA.md) · [Controles](evidencia_salidas_largas.txt)

**En cada padre, después de exactamente s impares y de otros h pasos, para 256≤h≤s/2 la fracción que queda sin certificar es de orden 1/√h.** Esto vale incluso si se permite a cada menor un reloj propio ilimitado, se buscan todos los menores y se admiten los dos vecinos de Leonas. Una sola fórmula para el menor ya obtiene el mismo orden en la cota superior.

## Lo que mide el resultado

En enteros positivos T divide los pares por dos y lleva cada impar a (3n+1)/2. Se continúa tras el 1. En cada uno de los [6800 padres](RAMA_IMPAR.md) poner

    n=a+Mt,    M=9·2¹⁶,    t≥0,    X=T¹⁶(n)=x+3ᵖt,    13≤p≤18.

Fijar s=v₂(X+1). Los h pasos se cuentan desde el sitio T^(16+s)(n), que ya es par. Un visitante de A es un m con 0<m<n y Tʲ(m)=A para algún j≥0. Hay certificado en A si hay visitante en A o, con c=A mod 3 distinto de cero, hay visitantes en ambos lados (A−c)/3 y 3A+c. [TresSitios.lean](TresSitios.lean) prueba que el certificado reduce a un menor y se conserva en todos los cortes siguientes.

Sea P(a,s,h) la densidad natural relativa de quienes **carecen** de certificado en A=T^(16+s+h)(n). Es lo mismo que carecer de él hasta ese paso. Para una constante absoluta C₀,

    1/(24√h) < P(a,s,h) ≤ C₀/√h,       s≥2h, h≥256.

Para cada h y s se toma primero el límite en los orígenes. Existe por [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md) aplicada en las clases binarias de cada palabra. Cada destino es inyectivo en la clase y está acotado por una constante por n. Para relojes acotados hay sólo una cantidad finita de fórmulas inversas, con congruencias y desigualdades lineales. Al liberar los relojes, el error en densidad superior tiende a cero. La estimación también acota por abajo la fracción sin visita directa y por arriba la que sigue pendiente usando únicamente el centro.

## 1. Cómo se conecta la copa

Escribir X+1=2ˢq. Por [el octavo nivel](SALIDA_OCHO.md) existe m menor que n con Tʲ(m)+1=(X+1)/256. Si hubo algún par en las primeras 16 entradas sirve m=(X+1)/256−1, j=0. Con las 16 impares sirve m=(n+1)/256−1, j=16. Tras s−8 pasos más del visitante y s del sitio X, se comparan

    u=3^(s−8)q−1,    3⁸(u+1)−1.

Si en h pasos simultáneos coinciden los sitios y el primero ha leído ocho impares más, hay visita al centro. [ColaSalidas.lean](ColaSalidas.lean) comprueba esta implicación. En la rama con al menos s impares, u recorre los restos binarios uniformemente. Fijar exactamente s sólo exige q impar, lo que aumenta cualquier probabilidad a lo sumo por dos. La [cota de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) para g=8 y aditivo 3⁸−1 da la cota superior. Se usa la misma semilla en las dos órbitas.

## 2. Cómo escoger salidas difíciles

Primero fijar **al menos** S impares, X+1=2^S Q. Mirar D=2l pasos adicionales con l≥128 y 4S≥15l. Se probará que una proporción ≥1/(4√D) de las palabras de D pasos deja sin certificado a más de la mitad de su propia clase binaria.

Cada palabra tiene peso u, su número de entradas impares. Si se aplica formalmente a −1, sin comprobar las paridades, se obtiene C/2ᴰ. En el tiempo i el numerador comienza en −1, permanece igual con P y cambia a 3C+2ⁱ con I. En el origen verdadero se llega a

    A=(3^(S+u)Q+C)/2ᴰ.

Las 2ᴰ palabras tienen el mismo peso probabilístico porque 3^S Q−1 recorre todos los restos binarios. El término C nunca es múltiplo de tres, por la última I o por la ausencia de I. Para un peso u fijo no hay dos palabras con el mismo C. La integridad del resultado determina Q módulo 2ᴰ y ese resto determina todas las paridades.

Por cada C guardar la palabra de **máximo** peso U(C). Tomar el conjunto de C con U(C)≥l. Contiene al menos binom(2l,l) términos, por las palabras de peso l. Para el centro de peso u=U(C), los tres sitios se escriben (3^(S+b)Q+B)/2ᴰ.

| Sitio | b | B |
|---|---:|---|
| Centro | u | C |
| Izquierdo | u−1 | (C−c·2ᴰ)/3 |
| Derecho | u+1 | 3C+c·2ᴰ |

Aquí c=C/2ᴰ módulo 3, tomado en {1,2}. Llamar admisible al sitio si B no figura en la tabla de términos o si U(B)≤b. El centro lo es. Si el derecho falla, su término R tiene U(R)>u+1 y figura por tanto en el conjunto inicial. Como R/2ᴰ da el mismo c módulo 3, su izquierdo vuelve a C y es admisible. El envío C↦R es inyectivo, pues se recupera c y después C. Así cada centro que falla por ambos lados se inyecta en uno que sirve. Se conserva al menos la mitad de los términos iniciales.

Queda una palabra por cada centro conservado. La proporción es al menos binom(2l,l)/(2·4ˡ)≥1/(4√D). Basta la desigualdad binom(2l,l)/4ˡ≥1/(2√l), por inducción desde 1 usando (2l+1)²≥4l(l+1).

## 3. Qué visitas puede haber en un sitio admisible

Trabajar dentro de la clase de una palabra elegida. La condición binaria no altera los restos ternarios de t. Deshacer una visita al objetivo con parámetros b,B. Tras v inversiones impares y r pares la pendiente respecto a n es

    λ=(3ᵖ/M)·2^(r+b−D)·(3/2)^(S+b−v).

Si v≤D es mayor que uno. En efecto b≥l−1, S+b−D≥2l y (3/2)^(2l)>2^(l+1). Por imagen pequeña podemos descartar en densidad las palabras de pendiente estrictamente mayor que uno, trabajando primero a reloj acotado. Deshacer los primeros D pasos, de los que w son impares. La parte formal B/2ᴰ se convierte en un **entero** z, pues el antecesor real vale

    3^(S+b−w)Q + z.

Si z=−1, el visitante ha pasado por un nivel 3^(S+k)Q−1 con k=b−w. La palabra de esos D pasos lleva formalmente −1 a B/2ᴰ. La admisibilidad obliga a w≤b, luego 0≤k≤D+1. Todos estos casos, para el centro y el lado elegido **juntos**, cuestan menos de 0,495 por [la cota de niveles](NIVELES_SIN_TOPE.md). Si z=0 el antecesor es múltiplo de tres y sólo admite inversiones pares, sin posibilidad de bajar la pendiente.

### Los demás enteros

Un valor formal inicial z, llevado D pasos con w impares, da numerador 3ʷz+e con 0≤e≤3ʷ2^(D−w)−2ᴰ. [SalidasLargas.lean](SalidasLargas.lean) lo demuestra por inducción. Como |B|/2ᴰ≤3(3/2)ᵘ, se sigue que

    |z| ≤ 2^(D−w) [1+3(2/3)ʷ(3/2)ᵘ].

Para la cota sobre B, la coordenada formal aumentada en uno sale de cero y cambia a (x+1)/2 en P y a 3x/2 en I. Por tanto está entre cero y (3/2)ᵘ. El derecho está entre −3 y 3(3/2)ᵘ, y el izquierdo también satisface la cota.

Seguir invirtiendo hasta consumir S+b impares en total o llegar al visitante. En todo instante con v≤S+b la parte formal sigue siendo entera, porque la parte principal es 2^(v+r−D)3^(S+b−v)Q. Una inversión par duplica el término formal. La impar lo lleva a (2z−1)/3. Fuera de 0 y −1 se permanece fuera, y cada inversión impar legal multiplica la magnitud a lo sumo por 3/4. Llamar zᵥ al entero en el punto considerado, con r pares en total. Por tanto

    1 ≤ |zᵥ| ≤ 2^(r+b−D) (4/3)^(S+b−v) α,

donde se puede tomar

    α = (32/3)·2ˡ·(3/4)^(S−l) < 1/20000.

En detalle, al dividir la cota de magnitud por los factores externos a α basta acotar

    2^(D−b)(3/4)^(S+b−w) [1+3(2/3)ʷ(3/2)ᵘ]
    ≤ (8/3)·2^(D−u)(3/4)^(S+u−D) [1+3(3/4)ᴰ(3/2)ᵘ].

Se usaron b≥u−1, w≤D y (8/9)ʷ≤1. Los dos sumandos de la derecha decrecen con u. En u=l el corchete es 1+3(27/32)ˡ≤4. Para el último margen, 4S≥15l da α≤(32/3)·[(27/32)⁴·4/3]^(l/4) y l≥128.

Si la inversión termina antes de S+b impares, la desigualdad anterior implica λ≥(3ᵖ/M)(9/8)^(S+b−v)/α>1. En otro caso detenerse exactamente en v=S+b. Se ha alcanzado

    U=2ᴶ(X+1)+zᵥ,   J=r+b−D,   1≤|zᵥ|≤2ᴶα.

### Sumar por sitio y no por palabra

Para cada J hay a lo sumo 2·2ᴶα enteros zᵥ posibles. Todos los recorridos con el mismo par J,zᵥ llevan al mismo sitio del mismo n. Se cobra una vez. Como 2ᴶα≥1 se tiene J≥7. Desde U hay que invertir al menos otros p impares para que la pendiente pueda bajar de uno. Incluso al invertir p impares consecutivos se tiene 2^(J+p)/M≥2²⁰/M>1.

Por el [potencial de primeros cruces](TRES_SITIOS.md#techo-aun-sin-límite-de-reloj-del-visitante) el coste desde U es a lo sumo

    M²(4/15)ᵖ·4^(−J) ≤ 12000·4^(−J).

Cada bloque de pares seguido de un impar permite una sola paridad del número de pares, lo que da 4/15 al sumar las potencias de 1/4. Cuando se agotan los p factores de tres, cada impar adicional fija una cifra ternaria de t. La masa dividida por la pendiente relativa al cuadrado se reparte en 1/4 y 3/4 entre ambos hijos y domina la masa en los primeros cruces. La pendiente después de agotar los factores nunca es exactamente uno, por el factor 9 de M.

Para J desde el mínimo con 2ᴶα≥1, la suma de 2^(−J) es a lo sumo 2α. El coste por sitio es a lo sumo 48000α². La suma del centro y un lado está por debajo de 0,005. Junto con 0,495 para los niveles, la fracción certificada es estrictamente menor que 1/2. Si faltan esas dos visitas, no hay certificado de tres sitios.

## 4. Exigir que la racha acabe exactamente en s

Fijar ahora h≥256 y s≥2h. Tomar L=⌈h/32⌉ y D el primer par ≥h+L. Así D=2l, l≥128 y D≤2h. De las palabras del apartado 2 quitar las que comienzan por L impares. Su masa 2^(−L) es a lo sumo 1/(8√D), pues L≥8 y 4ᴸ≥4096L≥64D. Queda al menos 1/(8√D) del conjunto de todas las palabras.

Agrupar por la longitud a de la racha inicial de impares, 0≤a<L. La proporción de cada grupo completo es 2^(−a−1). En algún grupo la fracción seleccionada es al menos 1/(8√D), pues esos pesos suman menos de uno. La selección sólo usa las palabras formales y es independiente de S. **Para ese grupo tomar S=s−a.** Se cumple 4S≥15l y D−a≥h. Dentro de la rama de S impares el grupo elegido describe precisamente la población de longitud exacta s. Todas sus palabras son equiprobables.

En cada palabra seleccionada queda más de la mitad sin certificado al final de D pasos. Por conservación, ya estaban sin certificar h pasos después de la racha exacta. Por tanto P(a₀,s,h)>1/(16√D)>1/(24√h) en cada padre a₀. [ColaSalidas.lean](ColaSalidas.lean) comprueba la transferencia de cortes y los márgenes del recorte.

## Alcance y contraste

La misma ley de orden se obtiene desde un solo visitante o desde todos los de los tres sitios. Pueden cambiar los coeficientes. El resultado no describe el tiempo posterior a s/2 ni da un límite inferior para un origen que nunca se reúna. La población de longitud s tiene peso 2^(−s−1) en el padre. Una ley relativa sobre esa población no sustituye el [objetivo global de la copa](ESCALAS.md).

[El control](control_salidas_largas.py) compara palabras formales con trayectorias físicas, comprueba las fusiones con el nivel anterior y la inyección de términos. [Evidencia y axiomas](evidencia_salidas_largas.txt). Tras compilar TresSitios, SalidaFamilias y RachasSinTope en el directorio de LEAN_PATH, ejecutar

    lean -o "$directorio/CuartoSalida.olean" CuartoSalida.lean
    lean -o "$directorio/SalidasLargas.olean" SalidasLargas.lean
    lean ColaSalidas.lean
    python3 -B control_salidas_largas.py --ruta . --tope 18 --racha 200

Los lemas formales abarcan errores, contracción, vecinos, reducción por el octavo nivel y márgenes. El argumento de selección, el paso a densidad, el censo de niveles y el resultado probabilístico de Cigarras tienen prueba escrita o cálculo independiente fuera de Lean.
