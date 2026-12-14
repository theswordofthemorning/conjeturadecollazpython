# Una identidad con potencias de tres y tres progresiones de raíces

[Dos desplazamientos positivos](DosRaices.lean) · [Equivalencia](LeyPositiva.lean) · [Escala por 3](EscalaTres.lean) · [Exponentes restantes](BaseExponentes.lean) · [Control](control_ley_positiva.py) · [Evidencia](evidencia_ley_positiva.txt)

## Qué pregunta se ha aislado

En enteros positivos se usa T(n)=n/2 en pares y (3n+1)/2 en impares. Escribimos x∼y si Tⁱ(x)=Tʲ(y) para i,j≥0 independientes. Con R(x)=9x+2, un acierto significa x∼Rᵈ(x) para algún 1≤d≤7. Para a≥1 se considera la afirmación

    L(a)   ⇔   para todo t≥1 con 3 ∤ t,   t ∼ 3^a t+1.

El cuantificador incluye los t pares. Para t impar, L(1) se verifica directamente en ese t. Estos son los resultados certificados.

1. **L(49) equivale a que haya acierto en todos los términos de las tres progresiones de la tabla.** Cada una ocupa una parte de las primeras posiciones de [Q](SEGUNDA_IMAGEN.md), con ν₃(4x+1)=4.
2. Para a≥1, L(a) implica L(a+1). Además L(a) implica 3^r t∼t para r+1≥a y 3 ∤ t. Así las tres progresiones dan un gemelo menor a cada múltiplo de 3^48, si se prueban sus aciertos.
3. **Collatz equivale a L(2)** y también a L(1) o a n∼3n para todo n≥1, cada condición por separado. Falta establecer L(49) y sigue abierta la implicación de L(49) a L(2).

| Familia | Origen con k≥0 | Parámetro al aplicar el traslado |
|---|---|---|
| A | 39449612 + 2^103·243k | k |
| B | 220868066 + 2^132·243k | k |
| C | 2^126·(47+243k) | u=47+243k |

Las tres preguntas por sí solas no se presentan como un criterio demostrado de Collatz. El [corte de 21](CORTE_FASES.md) sigue siendo un criterio global.

## Dos desplazamientos positivos

Sea V(a,p,t)=3^p t+a y F(t)=V(1,49,t). Si al aplicar l pasos a Rᵈ(b) se llega a a con s salidas impares, al sumar 2^l·3^r t al origen b se llega a V(a,s+2d+r,t). El sumando conserva las paridades hasta el paso l y el salto d multiplica la pendiente por 9^d.

| Familia | l | Salida de d=0 | Salida de cada d entre 1 y 7 |
|---|---:|---|---|
| A |103|V(1,49,k)|V(1,54,k)|
| B |132|V(2,71,k)|V(1,70,k)|

El [cálculo de las dos filas](DosRaices.lean) se decide sin axiomas en el núcleo de Lean. Si se tienen los aciertos en A y B, sus salidas respectivas se reúnen. Por ejemplo, el primer enlace junto con la sustitución k←3^j k permite avanzar de cinco en cinco a partir del exponente 49.

Como T(V(1,p,2t))=V(2,p+1,t), la segunda fila da V(1,70,t)∼V(1,70,2t). Se sustituye t por 3^4 t para obtener el exponente 74. La primera fila permite volver cinco veces de cinco en cinco en ambos lados. Luego

    F(t) ∼ F(2t).

También T²(V(1,p,4t))=V(1,p+1,t). Así F(t)∼F(4t)∼F(3t). Quedan unidos a F(t) todos los V(1,p,t) desde p=49 y todos los V(2,p,t) desde p=50. Hasta aquí t es cualquier natural, incluido cero.

La recíproca también vale. De F(t)∼F(2t) para cada t se recuperan los enlaces con V por los mismos pasos. Esto une las dos salidas de A entre sí y las dos de B entre sí. Cada origen se reúne entonces con su primer salto. Por tanto **A y B juntas equivalen a F(t)∼F(2t) para todo t**. [dos_filas](LeyPositiva.lean).

## El papel de C

Para y=2^126 u los resultados de los saltos al paso 126 son los siguientes.

| d | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| a |2|1|1|1|1|2|2|
| p |65|65|72|67|68|76|76|

Cada visitante llega a V(a,p,u). El origen llega a u. Los enlaces de A y B muestran que el acierto de C implica u∼F(u) siempre que u≡47 módulo 243. Esta congruencia equivale exactamente a 4y+1≡81 módulo 243.

Para cada t no divisible por 3 existe 0≤j<162 con 2^j t≡47 módulo 243. [unidades y elegir](DosRaices.lean) comprueban la cobertura completa. Poniendo u=2^j t se obtiene t∼u∼F(u)∼F(t). Esto prueba L(49).

## La vuelta desde L(49)

Para cualquier a se pasa de L(a) a L(a+1) aplicando la hipótesis a 4t y la igualdad de dos pasos anterior. Por tanto L(49) reúne con t todos los V(1,p,t) desde p=49 cuando 3 ∤ t, y por el paso impar reúne también V(2,p,t) desde p=50. Si k>0 es múltiplo de 3, escribir k=3^i t con 3 ∤ t y trasladar i al exponente en ambas salidas de A y B. Para k=0 las salidas están en {1,2}. Así se obtiene el primer salto en ambas progresiones. En C basta d=1 con salida V(2,65,u), pues 3 ∤ u. [DosRaices.equivalencia](LeyPositiva.lean).

## De la identidad al descenso

Si t es impar y 3 ∤ t, las posiciones 3^r t y 3^(r+1)t+1 coinciden después de un paso. Por tanto L(a) con a≤r+1 identifica 3^r t con t. Si t es par, se retiran los mismos factores de 2 de ambos lados y se aplica el caso impar. [quitar](LeyPositiva.lean).

En particular L(2) quita todos los factores de 3 y da n∼3n para todo n positivo. Para ver que esta última identidad implica Collatz, se busca un m positivo menor que n en la misma clase, para n>1.

| Caso, en orden | m | Justificación |
|---|---|---|
| n par | n/2 | Un paso |
| 3 divide a n | n/3 | Invariancia por el factor 3 |
| n≡2 módulo 3 | (2n−1)/3 | T(m)=n |
| n≡1 módulo 4, impar | (3n+1)/4 | Dos pasos |
| Resto, n≡7 módulo 12 | (2n+1)/3 | T²(n)=T³(9m) y 9m∼m |

La última igualdad usa T²(n)=(9n+5)/4 y T(9m)=9n+5. La inducción fuerte cierra la prueba bajo la hipótesis. La recíproca es la reunión en 1. [EscalaTres](EscalaTres.lean).

## Qué queda entre 49 y 2

El [descenso posterior por la parte coprima con 3](NUCLEO_POSITIVO.md) establece la equivalencia con L(a) hasta a=7. También da otra manera de completar las tres progresiones con una sola familia de encuentros. Se conserva aquí la partición anterior.

Hay una partición explícita si se conservan las tres progresiones. [DosRaices.pendientes](BaseExponentes.lean) prueba que Collatz equivale a sus aciertos más las siguientes reuniones para enteros t≥1 con 3 ∤ t.

- 3^r t∼t para 1≤r≤47 cuando 3^r t≡3 módulo 4.
- 9t∼t para t≡5 módulo 8.

En efecto, los números pares y los impares de resto 1 módulo 4 ya descienden. En un múltiplo de 3 de resto 3 módulo 4, los exponentes desde 48 se cubren por L(49). Para n≡7 módulo 12, la tabla usa m=(2n+1)/3≡5 módulo 8. Si 3 divide a m, entonces n≡31 módulo 36 y T³((8n−5)/9)=n da un gemelo menor sin hipótesis. De otro modo se aplica la segunda reunión.

Cada condición pendiente contiene infinitos números. Las 47 alturas son suficientes en esta partición, sin afirmación de minimalidad. Ni las tres progresiones ni los encuentros restantes se han probado en general.

## Comprobación independiente

El [control entero](control_ley_positiva.py) recorre las dos tablas, comprueba los 162 residuos, la partición para 2≤n≤100000 y los bordes 47 y 48 con enteros grandes. El control verifica los traslados y el reparto de los casos. La prueba de suficiencia es la de Lean 4.32.2, con propext, Classical.choice y Quot.sound en las equivalencias. La [evidencia](evidencia_ley_positiva.txt) se compara desde [comprobar_ocho.sh](comprobar_ocho.sh).
