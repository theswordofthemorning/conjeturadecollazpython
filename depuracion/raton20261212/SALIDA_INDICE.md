# El quinto salto puede adelantarse sin límite a los otros seis

[Las diferencias 33 y 153 en P](ENLACE_SALIDA.md) · [El multiplicador fijo](INDICE_FIJO.md) · [Criterio de una familia](FAMILIA_VEINTE.md) · [Prueba de Mersenne](PRUEBA_MERSENNE.md) · [Control](control_salida_indice.py) · [Evidencia](evidencia_salida_indice.txt)

## La ventaja entre encuentros finitos

Usamos T(n)=n/2 en los pares y (3n+1)/2 en los impares, incluso después de llegar a 1. Para R(x)=9x+2, llamamos F_d(y) al menor max(i,j) con i,j≥0 y Tⁱ(y)=Tʲ(Rᵈ(y)). La unidad es un paso de T. Estos relojes son independientes. F_d podría no existir en general.

    s=815+2r,   m=s+57,   j₀=12+2^s t,
    y=Y(j₀)=27·2^54·9^j₀−16180,    r≥0,   t impar positivo.

**Teorema.** Fijemos t=1. Para cada N≥0 hay una progresión aritmética infinita de r tal que los siete F_d(y) son finitos y

    F₅(y)+N < F_d(y)    para todo d∈{1,2,3,4,6,7}.

Para cada r de la progresión las ocho órbitas pasan por un vértice común al mismo tiempo. Hay una primera cita con el quinto salto y una espera adicional de más de N pasos para que pueda reunirse cualquiera de los demás, incluso cambiando ambos relojes. [quinto y ventaja](SalidaVentaja.lean).

El quinto es también el adelantado para todo t fijo de resto 1 o 3 módulo 8. Si t tiene resto 5 o 7 se adelantan conjuntamente el primero y el segundo a los otros cinco. En este último caso se acotan ambos plazos, sin exigir igualdad de sus mínimos. En cada caso se construye una progresión que depende de t y N.

Esto distingue dos comparaciones. [Optimizar por separado sobre t](MARGEN_SEPARACION.md) daba una diferencia de 19 pasos entre exigir d=1 y permitir los siete. Al mantener **el mismo y** en ambas preguntas la diferencia no tiene cota. Los resultados son compatibles. El número que minimiza un plazo puede ser distinto del que minimiza el otro.

## Una fila exacta del mapa

Para t=1 hay un a<1025+2^1867 tal que para **todo** r=a+2^1867 j, j≥0, los plazos mínimos son los de esta tabla.

| Salto d | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
|F_d(y)−m|1790|1790|1790|1790|1280|1790|1869|

El quinto se adelanta **510 pasos** al siguiente. [SalidaEjemplo](SalidaEjemplo.lean) certifica el residuo de 1869 bits y la existencia de la progresión. Para cada plazo muestra la cita y excluye el paso anterior con los dos relojes libres. El [entero a calculado](evidencia_salida_indice.txt) se obtuvo por logaritmo modular en Python. La demostración de existencia en Lean es independiente de ese cálculo de a.

## Qué ocurre al salir de la imitación

Tomemos el cociente Q y el parámetro z del [análisis anterior](INDICE_FIJO.md).

    9^(2^s t)=1+2^(s+3)Q(s,t),    z=3^(453+r)Q(s,t).
    Tᵐ(y)=2+z,    Tᵐ(Rᵈ(y))=1+3^g z,
    g=20,20,9,9,63,25,36    por orden de d.

Sea c=3 si t≡1,3 módulo 8 y c=5 si t≡5,7. Consideramos k≥768, r≥k y z+c=2^k n. Si n es impar, k es exactamente la valoración de z+c. La salida al cabo de k pasos más tiene la forma

    T^(m+k)(y)      = 3^u n−1,     u=k+3−c,
    T^(m+k)(Rᵈ(y)) = 3^q n−b,     q=w+g.

Para calcular b,w se parte de c·3^g−1 y se itera k veces el mapa de magnitudes negativas U(x)=x/2 en el par y (3x−1)/2 en el impar. Se obtiene b como valor final y w como número de salidas impares. El origen imita −1 para c=3. Para c=5 imita primero −3, −4, −2 y después −1. La condición de n impar permite precisar el final de ese prefijo.

En la tabla, cada entrada da el valor b tras 460 pasos, el peso acumulado w y los impares en los 33 pasos siguientes. Al cabo de esos 33 pasos b se repite.

|g|c=3|c=5|
|---:|---:|---:|
|20|25, 274, 21|1, 405, 33|
|9|136, 287, 21|25, 285, 21|
|63|1, 244, 33|34, 229, 21|
|25|25, 269, 21|10, 277, 22|
|36|10, 258, 22|10, 262, 22|

[SalidaIndice](SalidaIndice.lean) y [SalidaSiete](SalidaSiete.lean) verifican los ciclos y cada uno de los 33 restos, y después inducen en el número de vueltas. Para todo k≥460 vale b≤136 y 0≤u−q≤⌊4k/11⌋. Los saltos que alcanzan −1 cumplen b=1 con una diferencia fija G=u−q.

|c|d con b=1|G|Pasos adicionales L que bastan en una subclase|
|---:|---|---:|---:|
|3|5|153|256|
|5|1 y 2|33|64|

En los demás saltos se tiene 3(u−q)≥k+8. Para c=3 y d=1 vale además 11(u−q)≥4k−31.

### Por qué la diferencia de pesos obliga a esperar

Si ambos relojes llegan antes o en m+k+l y k+l≤s+2, la [separación entera](IndiceOscila.lean) obliga a que sean iguales y sus pesos estén ajustados. Se avanza en paralelo hasta m+k+l. En los l pasos siguientes a la salida del prefijo, la rama retrasada debe recuperar u−q impares. Sólo puede recuperar uno por paso. Por tanto l≥u−q. [SalidaPesos](SalidaPesos.lean).

Para los saltos con b=1 hacen falta al menos G pasos adicionales. Los demás quedan excluidos hasta m+k+⌊k/3⌋ inclusive. Para c=3 el primer salto queda excluido hasta m+k+⌊(4k−32)/11⌋ inclusive. En estos usos r≥k asegura la desigualdad de separación requerida.

### Cómo adelantar los saltos indicados

Con b=1 la pareja a la salida se escribe como 3^G v−1 y v−1, donde v=3^q n. Para cada G de la tabla se encontró un v impar módulo 2^L que iguala las posiciones en L pasos y compensa exactamente G impares. El [núcleo de Lean](SalidaTestigos.lean) verifica los dos enteros directamente. No se afirma que L sea óptimo. La igualdad ajustada subsiste al añadir cualquier múltiplo de 2^L a v. La pendiente 3^q impar permite elegir una clase impar de n módulo 2^L.

[SalidaCifras](SalidaCifras.lean) conserva el multiplicador. Si z(r,t) ya tiene los primeros k bits pedidos, cualquier extensión de h bits se consigue mediante

    r' = r+2^(k−2)(v₀+2^h j),   0≤v₀<2^h,   j≥0,

si k+h≤815+2r+2. En efecto, en ese rango Q ya es constante módulo 2^(k+h). Cambiar r en 2i multiplica z por 9^i. El orden de 9 módulo 2^k obliga a que i sea múltiplo de 2^(k−3) para conservar los k bits. [SalidaExacta](SalidaExacta.lean) aplica esta propiedad al residuo de n y prueba la existencia de la subclase para cada k≥768. El caso t=1 usa c=3.

### Cómo conservar esa cita y reunir a los siete

Una vez elegido un residuo impar de n de h bits, se puede prolongar para añadir otra reunión sin perder las anteriores. Aplicamos [Dirigir.prolongar](PrefijoOnce.lean) a los dos sitios de salida, de desplazamientos 1 y b≤136, pendientes 3^u y 3^q, con diferencia de exponentes a lo sumo ⌊4k/11⌋. Se empieza en h₀=L. Tras incorporar el salto d basta el plazo adicional y la resolución en bits

    h_d=23 h_(d−1)+16⌊4k/11⌋+52.

La cota es suficiente y crece rápido. [armar](SalidaSiete.lean) anida los residuos para que cada reunión sea válida para toda prolongación posterior. Si hace falta más resolución, se avanza dentro de la progresión inicial conservando los k bits antes de fijar los nuevos. [subclase, todos y comun](SalidaComun.lean) dan una misma progresión con los siete plazos finitos y un vértice común al tiempo m+k+h₇. Tomar k=768+3N deja al menos N pasos extra de exclusión después de L. De aquí sale la ventaja estricta del teorema.

## Consecuencia para los pares de Mersenne

Si t≡1,3 módulo 8, para cada k≥768 existe una progresión de r con B=56+2^(s+1)t y Z_B=3^B−1 tal que el mínimo F de max(i,j) entre Z_B y Z_(B+4) cumple, poniendo h=s+3+k,

    h+⌊(4k−32)/11⌋ < F ≤ h+5940+16⌊4k/11⌋.

[SalidaIndice.mersenne](SalidaVentaja.lean) resta los 54 pasos iniciales comunes. Estos son ejemplos de demoras arbitrariamente largas **con reunión posterior probada**. Los tiempos se cuentan desde las Z. Para los números de Mersenne originales, llegar a Z_B y Z_(B+4) consume respectivamente B y B+4 pasos iniciales.

## Comprobaciones y límite

[comprobar_ocho.sh](comprobar_ocho.sh) incluye los nueve módulos y reproduce [control_salida_indice.py](control_salida_indice.py). La prueba usa enteros en Lean 4.32.2 con propext, Classical.choice y Quot.sound. El control recalcula las 330 fases de la tabla, construye los residuos simultáneos para t=1,5 y k=768,1024 y vuelve a iterar directamente los pares normalizados. Calcula los representantes de r por elevación bit a bit, sin materializar Y(j₀).

Queda abierto el encuentro para un r prescrito. Al elegir una prolongación que permite salir se dejan otras prolongaciones sin cubrir. Tampoco se ha probado la llegada a 1 ni la necesidad del quinto salto para el criterio global sin límite de tiempo. El siguiente problema es identificar las prolongaciones de n que no entran en las clases de reunión y estudiar su evolución.
