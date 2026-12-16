# Ratón, Leonas, Cigarras y Vicuñas · Coste de alcanzar la primera consulta

16 de diciembre de 2026 · [Barrera anterior](ENTRADA_MENOR.md) · [Reserva ternaria](ReservaTernaria.lean) · [Cadenas y franjas](CosteAcceso.lean) · [Evidencia](evidencia_coste_acceso.txt)

**En cada franja 2ʰ≤k<2^(h+1) con h≥7 hay un origen que exige más de ⌊(h−7)/2⌋ pasos en al menos uno de los dos sentidos para acceder a la primera ayuda de la inducción o al segundo sitio.** Con todos los pasos hacia delante hasta h y hasta ⌊h/61⌋ hacia atrás quedan al menos 2^(0,9101h) orígenes sin ese acceso para h suficientemente grande.

## Qué se cuenta

Sea T sobre positivos, n/2 en pares y (3n+1)/2 en impares, continuando tras 1. Fijar k≥0, x=9k+2 y y=R(x)=9x+2. La hipótesis Bien(l) identifica los dos sitios 9l+2 y 81l+20. Antes de usarla hay que alcanzar uno de ellos. Desde x se admiten pasos directos a T(a) o inversos a cualquier b con T(b)=a. Se termina al tocar por primera vez una de estas metas.

* El propio y.
* Cualquier a positivo con 12(a+1)≤x, base obtenida en [Fallo menor](FALLO_MENOR.md).
* Cualquiera de los dos extremos de cualquier Bien(l) con 0≤l<k.

Tocar una sola meta intermedia puede dejar pendiente el resto de la conexión. El coste aquí es sólo el de este acceso. Un camino con i pasos directos y j inversos que termina en A implica Tⁱ(x)=Tʲ(A). Se demuestra retirando la primera arista. Si era directa, se suma un paso al origen. Si era inversa, aplicar T a la igualdad restante suma un paso al otro reloj. A la inversa, dadas las dos fechas se puede avanzar por x y retroceder por la trayectoria de A, deteniéndose antes si aparece otra meta. Así la obstrucción vale incluso si se intercalan libremente los dos sentidos. Una igualdad afín que condensa muchas iteraciones se cobra por los pasos de T que representa.

## Cuántas cifras ternarias hacen falta

Supóngase que 2ⁱ divide x+1 y 3^(r+1) divide k. Si Tʲ(A)=Tⁱ(x) y

    2^max(j−i,0) ≤ 3ʳ,

entonces A≥6k+1 y A no es extremo de ningún Bien(l) con l<k. La [versión anterior](ENTRADA_MENOR.md#enunciado-local) reservaba una cifra por paso de exceso más una. Ahora un exceso m sólo exige r+1 cifras con r=⌈m log₃ 2⌉.

**Prueba.** Si j<i vale directamente la prueba anterior. Si j=i+d, en la [forma de la entrada](ENTRADA_MENOR.md#forma-de-una-entrada-a-la-racha) el factor q siempre es una potencia 3ʷ. En cada paso se conserva o se multiplica por tres. Se obtiene

    Tᵈ(A)=u+3^(w+r)·27n,   u+1≤3·3ʷ,   u=2, u=7 o u>20,

donde k=3^(r+1)n. Por 2ᵈ≤3ʳ se cumple (u+1)2ᵈ≤3·3^(w+r).

Al invertir los pasos pendientes conservar, con D pasos por invertir y c cifras por encima del factor 27, la desigualdad

    (u+1)2ᴰ ≤ 3·3ᶜ.

Si D>0 necesariamente c>0, ya que u≥1. En una preimagen par sustituir u por 2u y mantener c. El nuevo lado izquierdo no aumenta. En una impar sustituir u por (2u−1)/3 y bajar c en uno. El nuevo lado izquierdo es un tercio del anterior. En ambos casos la parte retirada sigue siendo múltiplo de 27. Positividad, integridad y el margen sobre el camino de 20 a 2 se conservan como en la [prueba del margen](ENTRADA_MENOR.md#retirar-las-cifras-comunes). Se llega a la misma exclusión para A. Lean comprueba el invariante y su aplicación a cualquier longitud.

## Una obstrucción en cada franja

Fijar m≥0 y el menor r con 2ᵐ≤3ʳ. Imponer simultáneamente

    k ≡ 0 módulo 3^(r+1),     9k+3 ≡ 0 módulo 2^(m+3).

Hay una clase módulo Q=3^(r+1)·2^(m+3)<72·4ᵐ. Si 2m+7≤h, entonces Q<2ʰ y la clase entra en la franja. Para i,j≤m se excluyen las metas menores por el lema anterior. La meta y queda excluida por las [tres fases de los sitios altos](TRIANGULO.md#ambos-sitios-altos), que sólo usan la congruencia binaria. Ningún camino alcanza la primera meta con ambos costes ≤m. Esto prueba la primera afirmación tomando m=⌊(h−7)/2⌋. El teorema [franja](CosteAcceso.lean) construye un k dentro de los dos extremos, además de certificar el coste. No se usa una estimación logarítmica externa en esta parte.

## Cuántos orígenes escapan a un reloj lineal

Fijar 0<c<1/50, m=⌊ch⌋ y a=log₃ 2. Sea N(h,c) el número de k de la franja que no admiten acceso con i≤h y j≤m. Puede imponerse además que x nunca baje de sí mismo hasta h y que no haya reunión en ambos relojes hasta h con ninguno de los primeros ⌊(log₂ h)/4⌋ términos Rᵈ(x), d≥1. Se obtiene

    liminf log₂ N(h,c) / h ≥ (1−2c) H₂(a(1−c)/(1−2c)),

con H₂(p)=−p log₂ p−(1−p)log₂(1−p). El lado derecho es una cota inferior.

Tomar el mismo r que antes y k múltiplo de 3^(r+1). En vez de fijar ahora el resto binario se elige un bloque de 2ⁿ parámetros consecutivos, n=h−m−4. Cabe porque 3^(r+1)<9·2ᵐ. La pendiente impar hace que x recorra todas las palabras de n entradas. Fijar s=m+⌈h^(9/10)⌉ impares iniciales y usar impares independientes de probabilidad p en las n−s entradas restantes de x, con

    a(1−c)/(1−2c) < p ≤ 2/3.

Hay margen porque a<16/25, como se comprueba con 3¹⁶>2²⁵. Los saltos se leen de esos mismos bits. Después de n las paridades quedan determinadas.

Se aplica la [estimación de signo y altura](ENTRADA_EXTERNA.md#cómo-conservar-el-signo-en-los-bits-que-faltan) con estos parámetros. Para h grande se empieza con el desfase positivo por debajo de 0,03h y hay n−s>0,95h pasos. El potencial hasta ⌊0,03h⌋ cuesta a lo sumo 0,66h+O(log h) en su parte determinista. Se conserva la holgura lineal para el cuarto momento. El riesgo de tocar cero desde el prefijo tiene la misma cota estrictamente menor que uno. Tras alcanzar el nivel, la vuelta hasta ⌊0,02h⌋ cuesta o(1) de masa aun sumando todas las distancias. Como h−n<0,02h para h grande, se conserva la separación en h. Para el paso a dos relojes se usa la [misma separación logarítmica](CONTINUACION_REAL.md#3-reunión-física-y-recuento) tras descartar los visitantes de peso menor que h/4.

Desde s hasta n la cota para log₂(Tⁱ(x)/x) es al menos s log₂(3/2)−O(h^(4/5)), salvo o(1) de masa. Hasta h basta usar el peso en n, que es (c+p(1−2c)+o(1))h. La condición sobre p equivale a

    (c+p(1−2c)) log₂ 3−1 > c log₂(3/2).

Por tanto a partir de s se tiene Tⁱ(x)>(9x+3)(3/2)ᵐ para h grande. Ninguna meta A≤9x+2 puede llegar con j≤m. Antes de s las menores están excluidas por la reserva ternaria y y por la separación ya demostrada.

Cada palabra típica tiene masa 2^(−(1−2c)H₂(p)h+o(h)). El descarte por peso bajo de los visitantes cuesta a lo sumo ⌊(log₂ h)/4⌋·2^(5h/6), despreciable pues (1−2c)H₂(p)≥0,96 H₂(2/3)>5/6. Queda masa positiva. Tomar el límite inferior y luego hacer bajar p al extremo abierto da la cota.

| c | p usado | Cota estricta de H₂(p) | Exponente garantizado para h grande |
|---|---|---|---|
| 1/100 | 638/1000 | 0,944 | 0,9251 |
| 1/61 | 642/1000 | 0,941 | 0,9101 |

Las comparaciones de altura y entropía de las dos filas están verificadas con enteros en Lean. En particular, con h/61 pasos inversos, la cuenta de accesos fallidos supera el [exponente suficiente 0,91](UMBRAL_CONOS.md). Esto impide obtener esa cota contando como excepciones todos los orígenes que no alcanzan la primera meta en esos plazos. La construcción no descarta otras pruebas de la condición suficiente.

## Testigo y controles

En h=20, m=6 el origen k=1156437 tiene x=10407935. La primera distancia total a una meta es 20. El extremo 61607081 del índice 760581 alcanza x en esos veinte pasos. Desde x faltan 120 hasta 1. Lean verifica este camino. La minimalidad procede de la búsqueda en anchura. El paso siguiente es estudiar qué cifras de k permiten certificar una entrada de este tipo cuando acaba el margen garantizado.

El [control independiente](control_coste_acceso.py) enumera 400 376 visitas con multiplicidad para la reserva ternaria. En doce franjas recorre el cuadrado completo de relojes del testigo elegido y busca por separado la menor distancia total hasta un tope. El rótulo >24 sólo afirma que no hubo contacto hasta esa distancia. Con las dependencias de [Triangulo](TRIANGULO.md#reproducción) en LEAN_PATH ejecutar

    lean --version
    lean -o "$LEAN_PATH/EntradaMenor.olean" EntradaMenor.lean
    lean -o "$LEAN_PATH/AltosTriangulo.olean" AltosTriangulo.lean
    lean -o "$LEAN_PATH/ReservaTernaria.olean" ReservaTernaria.lean
    lean CosteAcceso.lean
    python3 -B control_coste_acceso.py --alturas 7 8 9 10 12 16 20 24 30 40 48 55 --racha 9 --exceso 14 --distancia 24

La cuenta asintótica tiene prueba escrita. La obstrucción a caminos finitos no excluye una llegada posterior. El orden de inducción, los extremos permitidos y el coste en pasos de T son parte de la afirmación.
