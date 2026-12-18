# Ratón, Leonas, Cigarras y Vicuñas · Aislamiento y primer descenso hasta cuatro novenos

17 de diciembre de 2026 · C270, B261 y A260 · [Reserva fija](RESERVA_FIJA.md) · [Intervalo anterior](INTERVALO_RED.md)

## C270 · Una franja finita y todos los enlaces

T divide al par por dos y lleva al impar a (3a+1)/2, en positivos incluso tras 1. Sean h≥200000, N=2^(h+1), 2^h≤p<N. En la red están ambos lados 9k+2 y 81k+20 de **todos** los 0≤k<N. Desde cada fecha de 0 al plazo común se permiten las bajadas gratuitas P,D,R,V. Un enlace pide una hoja compartida. El descenso pide un camino a un [elegido](INDUCCION_IMPARES.md) de código inferior. Se cuenta una vez cada origen derecho elegido x=81p+20, de código w=2p+1.

* Para **cada 1≤E≤⌊4h/9⌋** hay al menos **2^(h−E−148)** índices p≡3 módulo 8 cuyos lados quedan aislados hasta E inclusive y tienen como única hoja s=54p+13.
* Para **cada 0≤d≤⌊4h/9⌋** hay al menos **2^(h−max(220,d+162))** índices cuyo primer descenso en la red ocurre exactamente en d. En d tienen un enlace directo a un elegido inferior y la marca mínima de sus propias hojas sigue siendo w. Para d>0 se impone aislamiento hasta d−1. Se usa p≡3 módulo 8 para las fechas positivas y p≡5 para la cero.

En particular en el extremo de la segunda fila quedan al menos 2^(5h/9−162) testigos. Los conjuntos por fecha de esa fila son disjuntos. Las dos filas no se suman. Estas garantías mejoran el [quinto de la altura](FECHA_RED.md). La primera no llega a seis quintos. La segunda no dice que el código propio se conserve hasta seis quintos. El lector inferior sirve para la inducción si se conoce la llegada desde los códigos inferiores.

## B261 · Contar las expresiones que llegan a la primera hoja

### Qué palabras hacen falta

Usar [C269](RESERVA_FIJA.md#c269--cuánto-cuesta-evitar-a-todos-los-demás-lectores), con p=3^89 n y F(x)≡3 módulo 4. Sea A un lector de s que llega a z=T^j A en j≤E pasos. Por la [ventana exacta](VENTANA_EXACTA.md), desde z hay una previa Yδ en cierta fecha i≤λ(z), donde λ es el reloj de la ventana. Poner ρ=3/2.

Para reconstruir z basta una semilla

    b+1 = 2^ε ρ^l (s+1),      ε∈{0,1},      l≥0 entero,                       (1)

y una palabra de P,D y L=VD, escrita en sentido de bajada de z a b. **No aparece LP.** Las inversas de las tres letras son 2u, (4u−1)/3 y (8u+1)/3 respectivamente.

En efecto, seguir la prueba de [VentanaExacta.suficiente](VentanaExacta.lean) guardando la fecha i. En i=0 ya se está en una previa, pues Yδ+1=3^δ ρ^(R+1)(s+1). Para δ=1 escribir 3=2ρ. En i=1 con D disponible el valor más uno es 2(Yδ+1)/3 y vuelve a valer (1). En los demás casos avanzar por P en el par y D en 1 módulo 4, restando una o dos fechas. En 3 módulo 4 con V permitida bajar de 2u+1 a u, restando una fecha por la [identidad vertical](TodasLasPrevias.lean). Queda i dentro de la ventana del hijo. Sin ninguna de las tres salidas sólo puede aparecer la previa al terminar la racha impar, porque todas las posiciones anteriores son impares. Si su longitud es r, la previa es Y₀ por el color 3. Se tiene r≤R+1 por ν₃(Y₀+1)=R+1, así que (1) vale con l=R+1−r.

El hijo u de V es impar con F(u)≡3. Sólo puede detenerse o seguir por D. Si se detiene, en (1) necesariamente ε=0 para u pues ε=1 daría F(u)≡1. Absorber la V en la semilla con ε=1. Si sigue por D, u≡1 módulo 4 y el color implica u≡1 módulo 8. El valor (3u+1)/4 es impar. Queda prohibido P inmediatamente después de L. La ruta termina pues los valores bajan.

### Comprobar la pendiente con el mismo origen

Sea G el producto de las pendientes inversas de la palabra, u el número de impares entre las j entradas desde A. Fijar la palabra ordinaria, la palabra de bajadas y (ε,l). Invertirlas desde la semilla da **una sola expresión afín para A en p**, de pendiente 81Λ, con

    Λ=(2/3)·2^ε ρ^l G · 2^j/3^u.                                               (2)

Es la misma Λ física de C269 para I=j+i, con i la fecha original de la previa. Para comprobarlo se puede cambiar p por p+2^a 3^b con a,b suficientemente grandes. Se conservan R, el color de x, todas las divisiones, las paridades, los órdenes binarios y colores usados en el recorrido finito y la paridad de las entradas de T hasta I. Esto se sigue porque cada valor es afín con denominador de potencias de dos y tres. El aumento conserva la positividad. La semilla vuelve a producir la misma previa en su fecha por las fórmulas anteriores, incluida la racha de r impares. Al remontar P,D y V se recupera la visita en I por las mismas identidades. Las dos previas se distinguen módulo 4. Restar las dos igualdades T^I A=Yδ da la igualdad de pendientes. No se necesita que el segundo índice pertenezca a la franja.

Además z−1≥G·2^ε ρ^l(s−1), porque cada inversa multiplica el valor menos uno por al menos su pendiente y lo mismo vale para (1). La fórmula afín de T da 2^j z≤3^u(A+2^j). Como A<162p, 2^j≤2^h≤p y s−1=54p+12, resulta

    Λ ≤ 2(A+2^j)/(3(s−1)) < 33/16.

Así C269 se aplica a cada expresión necesaria. Una expresión que dé un lector en varios n queda cubierta por **la misma clase** elegida a partir de uno de ellos, por la integridad en (1) de C269. Esto permite limitar el número de redondeos aunque las primeras entradas a la pendiente pequeña provengan de caminos distintos.

### Cuántas expresiones hay

Sea W el número de descripciones con Λ≤33/16. Para mayorarlo sumar (33/(16Λ))^γ sobre todas las descripciones, con γ=20/11. Una letra P,D,L aporta respectivamente

    a=2^(−γ)<0,284,    b=(3/4)^γ<0,593,    c=(3/8)^γ<0,169.

La suma de pesos de las palabras sin LP es menor que 512. En efecto se concatenan P o bloques de cero o más L seguidas de D, y al final se ponen cero o más L. La suma es 1/((1−a)(1−c)−b). [CuatroNovenos.gramatica](CuatroNovenos.lean) da también una cota uniforme por longitud finita.

Los dos valores de ε aportan 1+a<4/3, la suma en l es menor que 2 y la constante (99/32)^γ es menor que 10. Para el camino de j pasos, sumar las dos opciones por paso da (a+ρ^γ)^j≤(19/8)^j pues ρ^γ<2,091. La suma en j es menor que 2(19/8)^E. En consecuencia

    W < 2^15 (19/8)^E < 2^(h−E−162)          si h≥200000, 9E≤4h.              (3)

Bastan 19^500<8^500·2^624 y 500(15+E+162)+624E<500h. Las cuentas enteras están en [Lean](CuatroNovenos.lean) y [sus axiomas](evidencia_lean_cuatro_novenos.txt). La descripción de las palabras, la igualdad de pendientes y el paso de las sumas a las familias son pruebas escritas.

### Conservar los índices de cada fecha

Para la primera fila fijar R=E+2 y F(x)≡3 módulo 4. Es una clase binaria módulo 2^(E+4). Sólo aparece s en el propio lado por [B253](AISLAMIENTO_QUINTO.md#b253--el-obstáculo-entre-10-y-11). Al combinar con 3^89 divisor de p hay B≥2^(h−E−146) índices, pues 3^89<2^142. Los n forman una progresión de paso potencia de dos. Por C269 y (3) se descartan a lo sumo B/2+W y queda al menos B/4, como se quería.

Para d≥22 usar E=d en (3). Fijar R=d−3 y la [palabra de 21 entradas](FECHA_RED.md#la-clase-de-partida) después de R impares. Ahora sólo se pide 3^89 divisor de p. Queda una clase de período 2^(d+18)3^89, por lo que B≥2^(h−d−160). Eliminar los lectores ajenos de s hasta d por C269 y (3). Quedan al menos B/4 índices. Hasta d−1 las únicas hojas propias son s y t=T^R x/2.

* En d≥178, por [C264](SEGUNDA_HOJA.md) todo lector de t hasta d−1 ya lee s.
* En 22≤d≤177 se certifica la exclusión de otros lectores de t sobre cada clase completa con la nueva potencia 3^89. Se usa la [inversión afín de todas las ramas](INTERVALO_RED.md#cómo-se-certifica-una-clase-entera), sin condicionar la vertical al color. Este paso es un cálculo finito exacto externo a Lean.

Por tanto hay aislamiento hasta d−1. El [enlace de B256](FECHA_RED.md#el-lector-y-la-hoja-compartida) con el izquierdo elegido de índice (9p−3)/16 y los [márgenes desde R=19](INTERVALO_RED.md#fechas-de-22-a-177) sólo requieren el comienzo binario. En d la hoja T^(R+17)x es común y ninguna hoja propia tiene código menor.

Para 1≤d≤21 se usan directamente las [clases cortas](INTERVALO_RED.md#fechas-de-1-a-21), con al menos 2^(h−220) índices por fecha. Para d=0 usar la [clase 509](FECHA_CERO.md#un-lector-en-la-clase-5) fijando en aquella notación R=6. Quedan 2^(h−18) soluciones. Desde x la prioridad D,P,V de la ventana hace D,D,V,D,D,P hasta X. Luego el reloj agota la racha impar de X. Sólo se leen s y la hoja compartida con el elegido inferior, de marca superior a w.

## A260 · Invertir, reconstruir y comparar

El [control](control_cuatro_novenos.py) contrasta las pendientes calculadas por las palabras y por las fechas físicas. Para p≡3 módulo 8 menor que 8192 con F(x)≡3 módulo 4 se invierten todas las ramas libres desde s hasta 64s. De 80723 estados, 10578 usan L y 2898 de éstos también ε=1. En el corte N=2^(h+1) de cada p, con h su altura, aparecen 166 pares de p y otro lector de s hasta 16, de los cuales 46 usan L en su primera lectura. Así no bastaba eliminar las verticales.

En las 156 clases intermedias la inversión de t examina 239538 estados y no deja otro lector posible. Se recalculan 312 índices enteros por inversión directa y por el reloj de pares. Para cuatro alturas desde 200000 se comparan el tamaño de la progresión y la cota (3) sin redondeo decimal. En cada extremo se prueba también el encuentro de los dos lados. **No se atribuye a esos extremos el aislamiento garantizado para una fracción de la progresión.** [Evidencia](evidencia_cuatro_novenos.txt).

Desde esta carpeta se reproduce con

```sh
lean --version
lean CuatroNovenos.lean
python3 -B control_cuatro_novenos.py --fin 8192 --plazo 16 --factor 64 --desde 22 --hasta 177 --alturas 200000 200001 200007 225000
```
