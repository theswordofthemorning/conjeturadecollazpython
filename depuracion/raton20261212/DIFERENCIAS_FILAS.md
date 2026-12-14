# Una comparación común para las 96 filas

[Prueba de reducción](DiferenciaTrece.lean) · [Generador y conteos](diferencias_filas.py) · [Tabla de las filas](evidencia_diferencias_filas.txt) · [Origen de las dos colas](RACHAS_FILAS.md)

**Para cada índice que empieza con al menos 19 salidas impares después del quinto sitio, podemos elegir un menor de la misma fila y llevarlos a una misma comparación.** Para el mapa T que divide por dos los pares y envía los impares a (3x+1)/2, sean

    Fᵣ(k)=r+96k,   1≤r≤96,   k≥0,   P=T⁵(Fᵣ(k)),
    P+1=2^19 n.

Existen l<k y h≤19 tales que

    T²⁴(Fᵣ(k)) = 3^19 n−1,     T^(5+h)(Fᵣ(l)) = 3^6 n−1.

La regla permite más de 19 impares. El exponente 19 se corta en un sitio fijo. Por ejemplo en la fila 27 sirve k=77672+524288t, l=38819+262144t y h=18 para todo t≥0. Son todos los índices de esa fila con el comienzo prescrito.

El problema que queda en este conjunto es reunir x=3^6 n−1 con 3^13(x+1)−1. **Se ha demostrado la reducción. La reunión individual de esos dos sitios sigue abierta.** Fuera del conjunto queda también la cuestión de las otras rachas. Exigir que una reunión sea simultánea y con diferencia prescrita de impares es una condición suficiente para que dos miembros compartan futuro.

## Dos relojes imprescindibles para estas parejas

El mismo parámetro de la fila 27 da dos contraejemplos a sustituir los relojes libres por un reloj común. El [certificado Lean](DesfaseTrece.lean) distingue los puntos de partida.

- Para t=1, con n=279, los miembros 57788187 y 28892475 pasan por **692** en los pasos **159 y 74**. En el paso 183 están en 1 y 2 respectivamente. Nunca coinciden contando el mismo número de pasos desde los miembros originales.
- Para t=7, con n=1737, los miembros 359778075 y 179887419 pasan por **56** en los pasos **262 y 66**. Tras el corte de 24 y 23 pasos, quedan 238 y 43 hasta 56. Desde esos dos sitios cortados, al avanzar 252 pasos en paralelo se llega a 1 y 2. Esos dos sitios tampoco se reúnen jamás con un reloj común.

Si hubieran coincidido antes de la fecha de control, seguirían juntos en ella por determinismo. Después de ella alternan en 1 y 2 en fases opuestas. Todos los miembros de los dos ejemplos llegan a 1. La obstrucción afecta a la sincronía en los puntos de partida indicados, sin excluir otras elecciones de visitante ni contradecir la cota en densidad.

## Qué diferencias están permitidas

Para el resto de la nota usar u como longitud exacta de la racha inicial de impares de P. Ahora P+1=2^u n con n impar. El presupuesto B cuenta sólo las salidas pares del mayor, después del quinto sitio. Pedimos que el visitante menor, también desde su quinto sitio, use a lo sumo tantos pasos impares como el mayor. Los dos relojes son independientes.

En la [reducción de las rachas](RACHAS_FILAS.md#2-qué-filas-permiten-cada-diferencia-z), una diferencia z≥1 es admisible si existen los siguientes enteros.

- Se elige m≥1 que bajo G, mitad en pares y (3m−1)/2 en impares, llega a uno con b pasos pares, 0≤b≤z.
- Se elige d≥0 con 3^d≤2^δ y δ=d+z−b. Basta d≤2(z−b).
- Con p=T⁵(r), q=3^(1+número de impares en cinco pasos de r), se exige 2^δ(p+m)≡3^d(p+1) módulo q.

La columna «z ausentes» de la tabla es completa, incluso para z arbitrariamente grande. Para verlo, en cada fila se fija m₀ con q divisor de p+m₀ y d₀ con q divisor de 3^d₀(p+1). Si m₀ necesita b₀ salidas pares, esos dos testigos sirven para cada z≥z₀, donde z₀ es el primer entero positivo ≥b₀ con 3^d₀≤2^(d₀+z₀−b₀). Los cuatro datos aparecen en cada fila y z₀≤19. Para 1≤z<z₀ se enumeran todas las opciones invirtiendo G desde 1 y se contrastan con las correcciones de palabras.

**Quedan 33 listas distintas de ausencias. Todas están contenidas en {1,…,12}.** La unión es exactamente ese conjunto. En particular 13 es el primer z admisible simultáneamente en las 96 filas por esta regla. La única fila que impide 12 es la 59. En la 27 se permiten exactamente z≥9. En las filas 31 y 63 se permiten todos los positivos salvo 1, 3, 5, 7, 9 y 11.

Para z=13 se ha elegido en cada fila un testigo con τ+δ≤19, donde τ es el tiempo de m hasta uno. Es suficiente cortar al menor tras h=u−δ pasos, pues entonces Gʰ(m)=1. El quinto sitio del menor es

    A=3^d·2^(u−δ)n−m,    l=(A−p)/q.

La congruencia garantiza el índice entero. Al parar al mayor tras u pasos se llega a Y=3^u n−1 y al menor tras u−δ se llega a X=3^(u−13)n−1. La relación también vale si se corta tras sólo 19 impares, absorbiendo las potencias de dos adicionales en n. En ese corte el [teorema de Lean](DiferenciaTrece.lean) verifica para los 96 testigos la condición sobre k, el orden y los dos sitios para toda la progresión. La minimalidad de 13 es una afirmación sobre la regla de admisibilidad, obtenida por conteo exacto.

## Qué se consigue ampliando el presupuesto

Sea Fᵣ(B,u) la densidad natural relativa, entre índices con longitud exacta u, de quienes no tienen ninguna reunión en las condiciones anteriores. Para cada B≥1 y u≥3B esta densidad existe y es independiente de u. Uniformemente en las 96 filas y para u≥3B,

    Fᵣ(B,u) = Θ(1/√B)    cuando B tiende a infinito.

La cota inferior tiene constantes explícitas. Para las 86 filas en que z=1 es imposible se cumple lim inf √B Fᵣ(B,u)≥√π/2. Para las otras diez vale al menos √π/4. El resultado trata de densidad. Permite que haya excepciones en cada presupuesto.

### Criterio para un índice

Escribir Q=3^u n. Para cada z admisible entre 1 y B se comparan Y=Q−1 y X=Q/3^z−1. Se busca una fecha común con sitios iguales y exactamente z pasos impares más en la cola de X. Llamaremos a eso reunión equilibrada de las colas. Basta comprobar al terminar el último paso anterior a la salida par número B+1 de Y, porque el equilibrio se conserva después del encuentro. Esa fecha H existe para cada positivo, pues toda racha impar termina. El cero, si se usa para extender el mapa, es fijo.

Para u≥3B el criterio es necesario y suficiente por la prueba de las dos colas. En la vuelta a los miembros, si a la fecha de reunión se usaron e≤B pares del mayor, necesariamente z≤e, y se pone f=e−z+b. El testigo de admisibilidad suministra m,d y δ. El tramo inicial del menor tiene longitud u−δ≥3f. El quinto sitio A anterior es positivo porque m≤2^b y u−δ>b, y la congruencia da A≥p. La diferencia total de impares es d a favor del mayor. Para justificar el caso b=f=0 en la desigualdad estricta, se tiene z=e>0 y d<2e, luego δ<3e.

Con u fijo los residuos de Q son uniformes entre los impares módulo cada potencia de dos. Esto se deduce de la clase de n módulo 2q y de que 3^u es impar. Para un plazo h fijo basta mirar Q módulo 2^h. Los representantes se pueden cambiar mediante la traslación binaria del mapa. La igualdad de pesos ajustados cancela los cambios en el sitio. El primer paso de Y es par y luego sus paridades son bits justos independientes. Así la cola de H para B fijo tiende a cero. Los plazos finitos aproximan el criterio y prueban la existencia de la densidad y su independencia de u.

### Una sola comparación da la cota superior

Para B≥13 basta intentar z=13. Tras el primer paso par de ambos, los sitios son x y 3^13 x+(3^13−1)/2, con x uniforme en cada módulo binario y diferencia inicial de pesos 13. La [cota uniforme de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) da probabilidad O(1/√B) de no haberlos reunido en equilibrio al cabo de B pasos de las colas. Esos pasos gastan a lo sumo B pares.

Esta construcción también garantiza, para **cada u fijo ≥19**, que el visitante elegido con z=13 se reúne en las condiciones de impares para una fracción tendente a uno al crecer B. En esta afirmación sólo se usa la suficiencia de ese testigo. La clasificación exhaustiva por z para visitas con presupuesto B se aplica cuando u≥3B.

### Por qué no basta una ventana corta

Tomar h=2B+⌈B^(2/3)⌉. La probabilidad de H>h es o(1/√B). En efecto, sólo ocurriría con a lo sumo B pares en h pasos. Después del primero, el cuarto momento de la suma centrada de h−1 bits es (3(h−1)²−2(h−1))/16. Dividir por una desviación de orden B^(2/3) elevada a la cuarta potencia da O(B^(−2/3)).

Aplicar ahora la [partición por el último representante](ULTIMO_REPRESENTANTE.md#contar-los-extremos) en la fecha fija h. La clase C de cero contiene las diferencias que han alcanzado el equilibrio. Para índices que rebasen u se toman representantes modulares, como en esa prueba. Sólo agregan más opciones al acotar el fallo por abajo. Por estacionariedad, la probabilidad de que cero sea el último de C vale E(1/|C|). Las clases se agrupan por parejas, así que la probabilidad de no tener ningún compañero a distancia positiva ≥2 vale 2 E(1/|C|). En ese mismo cálculo, E|C|≤1+2√(2h/π)(1+o(1)) por reflexión del paseo de discrepancias.

Se descuenta la probabilidad de H>h. Si z=1 está excluido, sirve todo el último par. En las diez filas restantes sirve el último elemento. La desigualdad E(1/|C|)≥1/E|C| y h/B→2 dan las dos constantes anunciadas. Aquí se utiliza la clasificación de **todos** los visitantes con los presupuestos fijados.

## Cuenta exacta de la unión en la 27

El [programa](diferencias_filas.py) mantiene simultáneamente todos los z posibles. Los visitantes comparten el mismo bit del mayor en cada transición. Para i y j pares restantes se representa la diferencia por

    3^max(j−i,0)(Y+1) = 3^max(i−j,0)(X+1)−H₀.

La paridad de X se deduce de la de Y y H₀. Se actualiza la igualdad aplicando los pasos de T, se eliminan las parejas sin continuación posible y se fusionan estados idénticos. Si hay equilibrio se acepta. Si no quedan opciones se rechaza. Los dos resultados de leer un bit se promedian salvo en el primer paso, que es par. Si la rama impar deja el estado intacto, la ecuación p=(p+p₀)/2 da p=p₀. Es el único ciclo posible. En efecto, sin consumir pares del mayor los contadores de los otros caminos sólo pueden bajar, y para un paso OO con diferencia distinta de cero aumenta su valor absoluto. Se cuentan así todas las repeticiones con fracciones exactas.

| B | Densidad de éxito en la 27, para cada u≥3B |
|---:|---:|
| 18 | 1/524288 |
| 20 | 120817/8589934592 |
| 22 | 396773431/4398046511104 |
| 24 | 702094949621/2251799813685248 |

El primer valor coincide con el [recuento independiente de la ruta única](RACHAS_FILAS.md#qué-significa-para-la-fila-27). Los otros valores y la tabla de ausencias se reproducen con las órdenes siguientes tras compilar [los módulos previos](RACHAS_FILAS.md#reproducción).

```sh
lean -o "$LEAN_PATH/DiferenciaTrece.olean" DiferenciaTrece.lean
python3 -B diferencias_filas.py 24 --lean "$LEAN_PATH/Trece96.lean"
lean DesfaseTrece.lean
lean "$LEAN_PATH/Trece96.lean"
lean DesfaseTrece.lean
```

Lean 4.32.2 da únicamente propext, Classical.choice y Quot.sound para `DiferenciaTrece.testigo` y `filas`. Los dos ejemplos de desfase se verifican con propext. La clasificación de z, las masas y las cotas asintóticas combinan pruebas escritas y cómputos exactos. Quedan fuera de esa formalización.
