# Ratón, Leonas, Cigarras y Vicuñas · La misma demora con y sin lectores tempranos

17 de diciembre de 2026 · C261, B252 y A251 · [Seis quintos](RELOJ_SEIS_QUINTOS.md) · [Aislamiento](AISLAMIENTO_RED.md)

## C261 · El mismo índice en las dos preguntas

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, incluso tras 1. En la franja 2^h≤p<2^(h+1) el lado derecho yₚ=81p+20 tiene código 2p+1. Se cuentan las fechas desde cero y se permiten todas las bajadas gratuitas P,D,R,V. Una arista pide una hoja común. Fijar cualquier c≥0 entero y poner H=⌊6h/5⌋+c.

Para toda altura suficientemente grande se cumplen las afirmaciones siguientes.

* En **cada clase módulo cualquier entero impar fijo** hay al menos 2^(h/5) índices p≡3 módulo 8 sin hoja de código distinguido menor hasta H. Vale también para módulos impares m(h) con log₂ m=o(h), uniformemente en el residuo.
* En la red de índices 0…p se puede fijar además la primera fecha de descenso en red en 1, 2 o 3. En cada caso quedan al menos 2^(h/5) índices.
* En la **red completa de la franja**, de índices 0≤k<2^(h+1), hay al menos 2^(h/5) índices con ese mismo fallo del código propio hasta H y con el lado yₚ aislado hasta ⌊h/100000⌋ inclusive.

El último resultado impide incluso cadenas de longitud arbitraria durante el plazo corto. No afirma que se conserve el aislamiento hasta H. La exigencia de aislamiento sola admite un plazo corto mayor, como se muestra más abajo.

### Imponer una clase y una zona del corte

Tomar un módulo m impar, un residuo y un entero t con 2^t≥m. Restringir p a esa clase y a la zona superior

    2^(h+1) − m·2^(h−t) ≤ p < 2^(h+1).

En [la construcción anterior](RELOJ_SEIS_QUINTOS.md#1-parámetros-y-márgenes) sustituir la altura usada para contar cifras por h'=h−t y poner C=⌊h/5⌋+c+t. El plazo h'+C sigue siendo H. Calcular b,L,l,J,k con ese C y poner R=h'−2−k. La congruencia binaria del comienzo y la clase pedida dan por el teorema chino un período m·2^(R+2). La zona tiene exactamente 2^k representantes, y el paso de Z es ahora m·3^(R+5), todavía impar. El argumento de separación (6) usa solamente esa imparidad. En los tamaños se compara siempre con el p real.

Basta para los márgenes que h'/l≥4,991 y l sea suficientemente grande. En efecto J≤3,5(l+28)+1 y R+J=h'−l−2. Así se conservan (1) y todas las estimaciones siguientes. Para log₂ m=o(h) tomar t=⌈log₂ m⌉. Entonces h'/l tiende a 5000/1001>4,991. El recuento anterior no pierde el factor m en la zona elegida y da al menos 2^(h/5) parámetros, pues L≥⌊h/5⌋+⌊h/5⌋/1000.

Para las primeras fechas 1, 2 y 3 tomar respectivamente las clases 12 módulo 27, 8 módulo 81 y 164 módulo 243. Los índices de los visitantes son (16p−3)/27, (32p−13)/81 y 43+64(p−164)/243. Se aplica [la clasificación de los dos primeros pasos](RED_DOS_FECHAS.md) porque todas las hojas propias del plazo largo son al menos 54p+13. En la red ampliada a toda la franja siguen valiendo los enlaces y podría cambiar la exclusión de fechas anteriores.

## B252 · Una obstrucción para todos los visitantes

Fijar un plazo corto E≥0 y un límite de índices N>p. Supongamos que p>0, x=yₚ, y

    M=3^(3E+18),     M divide p,     M(N−p)≤p,
    2^(E+2) divide x+1,             F(x)≡3 módulo 4.                           (1)

Aquí F(a)=3^r u para a+1=2^r u con u impar. **El lado yₚ está aislado en toda la red de índices k<N a plazo E.**

Hasta E cada Tⁱx es 3 módulo 4 con F invariante. Sólo cabe R y ésta deshace el paso impar, o en i=0 lleva al terminal s=54p+13. En efecto s≡7 módulo 12, s+1=2(x+1)/3 y F(s)=F(x). La única etiqueta es s.

Supongamos que un origen A del corte alcanza s desde TʲA mediante n bajadas, j≤E. Como s>3p y N≤2p, [RadioEnlaces.profundidad](RADIO_ENLACES.md#b247--acotar-las-ramas-y-conservar-las-decisiones-verticales) da n<14+2j. En particular n+j+4≤3E+18.

### Invertir también en un valor que no es terminal

Invertir la palabra real desde s y evaluar las mismas funciones afines en 13. La segunda evaluación es racional. No se presupone que desde 13 sean movimientos legales. Las inversas libres son 2z, 2z+1, (4z−1)/3 y (3z+1)/2. Las inversas ordinarias son 2z y (2z−1)/3. Para cualquier prefijo de esta inversión, sea λ su pendiente y a su valor en 13. El valor real es a+54pλ. Se tienen

    λ=2^u 3^v con u,v enteros,    u+v≥0,     a+1≤14λ.                          (2)

Cada paso cumple g(z)+1≤pendiente(g)·(z+1). La suma u+v aumenta uno en 2z, 2z+1 y (4z−1)/3. Permanece igual en las dos ramas restantes. Si u≥0, entonces a es entero y tiene el mismo resto que el valor real módulo 81. En efecto v≥−(n+j) y las potencias de tres de p pagan el denominador y cuatro cifras adicionales.

**Positividad de a.** Tras las n inversas libres, escribir λ₀=2^u₀ 3^v₀ y d=max(0,−u₀). Todas las inversas libres cumplen g(z)−1≥pendiente(g)·(z−1), por lo que se está al menos en 1+12λ₀. Además λ₀≥(3/2)^d por u₀+v₀≥0 si u₀<0 y por crecimiento libre en los otros casos. Durante las primeras min(j,d) inversiones de T, el valor más uno conserva al menos dos tercios de su valor anterior mientras sea positivo. Sigue siendo al menos 12 en todo ese tramo. Cada inversa de T suma uno a u. Desde la d-ésima inversión todos los valores proyectados son enteros. Cada inversa de T que toma un entero positivo y da un entero lo mantiene positivo. Esto prueba a>0 al final, aun si no se agotaron las d inversiones.

### Separar el extremo real

En el extremo A=a+54pλ. Si u<0, de u+v≥0 se sigue que λ=3/2 o λ≥9/4. La segunda alternativa supera el corte pues A<81N y 81N≤82p. En la primera se tiene u+v=0. Sólo se usaron (3z+1)/2 y (2z−1)/3, que preservan exactamente la escala de z+1. Entonces A+1=3(s+1)/2=x+1. En el corte no hay una representación izquierda de x pues su índice sería 9p+2≥N.

Para u≥0 escribir λ=b/d con b positivo y d impar, d≤3^(n+j), de modo que 81d≤M. Por (1), 81dN≤81dp+p.

* Si A es derecho, a≥20 por su resto módulo 81 y su positividad. Por (2), 2b≥3d. La imparidad da 2b≥3d+1. Así Ad≥81pd+27p>81Nd.
* Si A es izquierdo, a≥2 por su resto módulo 9. De aquí 14b≥3d. Resulta 7Ad≥81pd>63Nd, imposible para A<9N.

[FranjaTardia](FranjaTardia.lean) verifica las exclusiones numéricas y el presupuesto de cifras. La construcción y positividad de la proyección son escritas. [Axiomas](evidencia_lean_franja_tardia.txt). A diferencia de la [proyección que conserva la palabra legal](CUATRO_INTERMEDIOS.md#un-segundo-argumento-para-trasladar-la-exclusión), aquí basta evaluar en el entero 13 y controlar las posibles fracciones.

### Combinar los plazos

En la construcción de C261 tomar E=⌊h/100000⌋, N=2^(h+1), m=M, residuo cero y t=⌈log₂(M²)⌉. Se garantiza M(N−p)≤M²·2^(h−t)≤2^h≤p. La elección de R da la condición binaria pues R≥0,49l supera E+2 para h grande. Para justificar los márgenes, t/h tiende a 6 log₂3/100000<1/10000. Por tanto el límite de h'/l es mayor que

    (1−1/10000) / ((1/5+1/10000)·1001/1000) > 4,991.

Se aplican a los mismos índices ambas conclusiones.

**Si sólo se pide aislamiento**, se puede tomar E=⌊h/11⌋ en todas las alturas grandes. Usar la misma zona y la condición x+1≡2^(E+2)u módulo 2^(E+4), eligiendo u impar con 3^(E+2)u≡3 módulo 4. Hay al menos ⌊2^(h−t−E−4)⌋ soluciones por el mismo argumento de períodos, con t=⌈log₂(M²)⌉. El exponente es positivo de orden h pues 1+6 log₂3<11. No se impone entonces la demora larga.

## A251 · Comprobar las dos preguntas sobre los mismos índices

[Construcción](control_franja_tardia.py) · [Ocho índices](origenes_franja_tardia_20261217.txt) · [Inversión](contraste_franja_tardia.py) · [Evidencia](evidencia_franja_tardia.txt)

Para h=32000, c=5 y E=5 se buscan dos posiciones de la racha en cada clase. Se guardan los índices en hexadecimal. El [reloj de pares](contraste_seis_quintos.py) contrasta los códigos sin usar las congruencias de la construcción. En los ocho índices el mínimo propio sigue siendo 2p+1 a 38405 pasos. Se trata de testigos seleccionados. El valor 5 del plazo corto se impuso directamente en el ensayo.

Para contrastar los enlaces a plazo corto se invierten primero todas las bajadas desde s y después de cero a cinco pasos ordinarios. Basta cortar las inversas libres por (3/2)^E·(81(N−1)+21)−1 pues T(z)+1≤3(z+1)/2 y las ramas libres invertidas crecen. Se comprueba la única etiqueta propia y se vuelve a recorrer cada lector encontrado. La búsqueda usa N=2^(h+1) y no presupone que el lector sea elegido.

| Clase de p | Índices | Otros lectores por índice hasta 5 | Primera fecha de un elegido inferior |
|---|---:|---:|---:|
| 12 módulo 27 | 2 | 1 | 1 |
| 8 módulo 81 | 2 | 1 | 2 |
| 164 módulo 243 | 2 | 1 | 3 |
| 0 módulo 3^33, en la zona superior de (1) | 2 | 0 | Ninguna hasta 5 |

**Borde que falla.** A h=18000, el mismo c=5 y la misma exigencia de aislamiento a E=5 gastan 105 cifras. En el primer candidato que pierde el margen, la visita en 4619 da una hoja de tamaño inferior a s cuyo código aún no es menor. El reloj de pares comprueba que no hay código inferior a 4629 y sí a 4630. La última línea de la evidencia identifica el índice por SHA-256 de su representación hexadecimal con prefijo 0x. La construcción asintótica no asegura el plazo largo en esa altura.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_franja_tardia.py --altura 32000 --adicional 5 --aislar 5 --semilla 261 --intentos 200 --origenes "$R/indices" > "$R/control"
cmp "$R/indices" origenes_franja_tardia_20261217.txt
python3 -B contraste_seis_quintos.py --origenes "$R/indices" >> "$R/control"
python3 -B contraste_franja_tardia.py --origenes "$R/indices" --aislar 5 --borde 18000 --adicional 5 --semilla 261 --intentos 200 >> "$R/control"
cmp "$R/control" evidencia_franja_tardia.txt
```

Compilar FranjaTardia con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
