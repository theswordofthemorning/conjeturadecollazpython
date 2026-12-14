# El primer encuentro de un Mersenne con su múltiplo por 729

[Origen del factor](NUCLEO_POSITIVO.md#prueba-de-fuego-y-mersenne) · [Dos relojes desde las cimas](RELOJES_MERSENNE.md) · [Control independiente](control_cimas.py) · [Evidencia](evidencia_cimas.txt)

Los [plazos variables por bloques](BLOQUES_RAMA.md) conducen a la [prueba de un solo bit](FRECUENCIA_NUCLEO.md).

## El plazo exacto

Trabajamos con enteros positivos y T(x)=x/2 para x par, (3x+1)/2 para x impar. Los relojes i,j≥0 son independientes y cuentan pasos de T. Escribimos M(A)=2^A−1, Z(A)=3^A−1, y x∼y cuando Tⁱ(x)=Tʲ(y) para algún par de relojes.

**Sea A impar, A≥39, con i,j≤A+33. Se cumple Tⁱ(M(A))=Tʲ(729M(A)) si y sólo si i=j=A+33 y A pertenece a una de estas cuatro clases módulo 2^31.**

| A módulo 2^31 | Z(A−14) módulo 2^33 | ν₂(Z(A+1)) | Primer descenso de Z(A) entre los exponentes menores |
|---:|---:|---:|---|
| 684105279 | 7890430274 | 8 | paso 33, a A−13 y A−14 |
| 736487199 | 7473203650 | 7 | paso 8, a A−1 y A−2 |
| 1025462047 | 265120194 | 7 | paso 8, a A−1 y A−2 |
| 1328278079 | 2904537410 | 8 | paso 33, a A−13 y A−14 |

En la última columna se parte de Z y se minimiza el mayor de los dos relojes. Las dos filas de altura 8 son las nuevas frente a la [partición anterior](RELOJES_MERSENNE.md#qué-queda-por-demostrar). El criterio del múltiplo por 729 queda resuelto en las cuatro. Su densidad natural relativa entre exponentes impares es 4/2^30=2^(−28). Los exponentes fuera de esas clases requieren más tiempo si se reúnen mediante el factor 729.

[PodaM.exacto](PlazoNucleo.lean) comprueba el resultado desde los números originales. [CatorceCimas.lean](CatorceCimas.lean) trata las cimas, alcanzadas en el paso A por ambos recorridos.

    T^A(M(A)) = Z(A),     T^A(729M(A)) = Z(A−14).

A partir de ahí M(A) y M(A−14) llegan al mismo punto con relojes A+33 y A−14+33 en las cuatro clases. La llegada a 1 de ese punto queda pendiente.

## Cómo se descartan ramas completas

El algoritmo de [PodaMersenne.lean](PodaMersenne.lean) se aplica a pares de formas x+3^p t e y+3^q t, con t≥0. Se busca el mismo valor tras r pasos y la igualdad de pesos p+s=q+u, donde s,u cuentan las entradas impares en esos pasos. La segunda condición se justifica para las cimas más abajo.

Si se cuentan s impares desde x, por inducción en r se tiene

    3^s x ≤ 2^r T^r(x) < 3^s (x+2^(r−s)).

Al anteponer un paso par queda una división más y se duplica el margen. En el caso impar se usa 1+2·2^(r−1−s') ≤ 3·2^(r−1−s') con s' impares en los r−1 pasos siguientes. La reunión con los pesos indicados exige

    p ≤ q+r,      3^p y < 3^q (x+2^(r−max(0,q−p))),

y las desigualdades intercambiando los lados. Los términos 3^(p+q)t se cancelan. Si falla una desigualdad se elimina todo el conjunto de parámetros, incluidos los arbitrariamente grandes.

Si pasan ambas pruebas, escribir t=2v+b, b=0,1. Poner X=x+3^p b. El nuevo lado es T(X)+3^(p+X%2)v. Hacer lo mismo a la derecha y repetir con r−1. En r=0 se exige x=y y p=q. El teorema **PodaM.lista** demuestra que el resultado recoge exactamente los residuos de t módulo 2^r que cumplen las dos condiciones.

## Las cuatro clases

Tomar C=A−14. Para r≤C, un encuentro con ambos relojes ≤r equivale a la igualdad en el paso r, por [sincronía de las cimas](RelojesMersenne.lean). Para una cima Z(B) con B≥r y B≥1, la desigualdad anterior implica

    2·3^(B+s) ≤ 3·2^r T^r(Z(B)),    2^r T^r(Z(B)) < 2·3^(B+s).

Si los valores finales son iguales, los exponentes B+s coinciden, pues cambiar en una unidad multiplica el extremo por 3. [RelojCimas.lean](RelojCimas.lean) prueba esta necesidad para cualquier separación entre exponentes.

C es impar. Escribir Z(C)=8t+2. Los dos sitios tienen primeras paridades par, impar, par. Después de tres pasos quedan

    1+3t,     (3^16−1)/8+3^15 t.

Se emplean los pesos iniciales 1 y 15. [TablaCimas.lean](TablaCimas.lean) evalúa la lista con el núcleo de Lean. Para 29 pasos adicionales es vacía. Para 30 quedan cuatro residuos de t módulo 2^30. La segunda columna de la tabla es 8t+2. Al escribir 3^C=3·9^((C−1)/2), [ClasesCimas.lean](ClasesCimas.lean) usa el período y la inyectividad de las potencias de 9 para obtener la primera columna. Para C=25,27,29,31 se comprueban directamente ambos relojes hasta 33.

## Por qué el reloj anterior a la cima no da un atajo

[SincroniaNucleo.lean](SincroniaNucleo.lean) da una ventana que sigue creciendo. Si H≥33 y A≥128+3(H−33), todo encuentro entre M(A) y 729M(A) con ambos relojes ≤A+H obliga a i=j. Se puede elegir H=33+⌊(A−128)/3⌋ para A≥128, incluso si A es par.

Avanzar los dos relojes hasta que el mayor llegue a A+H. El sitio que termina da T^H(Z(B)) para B=A o A−14. Ese número más uno no es divisible por 3^H. En efecto, por la [fórmula afín](BarreraMersenne.lean) el resto de 2^H(T^H(Z(B))+1) es e+2^H−1, entre 1 y 3^H−1. El otro sitio, si está en la subida y ya hizo al menos H pasos desde M(A), tiene su valor más uno divisible por 3^H. Para la subida del múltiplo se restan 14 al reloj a partir del paso 38.

Los tramos más tempranos se excluyen por tamaño. La condición sobre A,H da 3^(H+14)·2^A<3^A. En el borde A=128, H=33 se verifica con enteros, y al aumentar H en uno y A en tres se multiplican los lados por 24 y 27. Con menos de H pasos desde M(A) la cota superior para 2^H(Tⁱ(M(A))+1) es 3^H·2^A, menor que 3^(A−14). Para el múltiplo se usa el [traslado de 38 a 24 pasos](FuegoNucleo.lean) y para su prefijo inicial la desigualdad 2^H·3^38·729 ≤ 2^38·3^(H+14). Quedan dos relojes posteriores a la cima, donde se aplica la sincronía anterior.

Para los 45 exponentes impares desde 39 hasta 127, [PlazoNucleo.lean](PlazoNucleo.lean) compara el último valor de cada lado con todo el prefijo opuesto. Cualquier igualdad anterior persistiría al avanzar hasta ese borde.

## El mejor exponente menor y la inducción

En las dos clases de altura 8, si Z(C) con C<A alcanza Z(A) con los dos relojes ≤33, la [cota de distancia](CompararAlturas.lean) fuerza 1≤A−C≤33. Para cada diferencia se calculan los pesos módulo 2^33. Sólo 13 y 14 cumplen la condición necesaria. Las dos cimas menores ya coinciden en el paso 2. De ahí que ambas funcionen en 33 y ninguna antes. [MenoresCimas.lean](MenoresCimas.lean) certifica las dos clases. En las otras dos, la altura 7 da el paso 8 mediante [la bajada de dos](PRUEBA_MERSENNE.md#quince-clases-con-encuentro-en-el-paso-k1) y la igualdad de las cimas vecinas tras dos pasos. El control entero compara todas las diferencias de 1 a 33 en las cuatro filas.

[RestoNucleo.lean](RestoNucleo.lean) prueba que la llegada a 1 de **todos** los Mersenne positivos equivale a M(A)∼729M(A) sólo para los A que cumplen simultáneamente

- A impar y A≥39,
- A+1 fuera de las quince alturas de [OptimoMersenne.lean](OptimoMersenne.lean),
- (A−35)/2 distinto de 627 módulo 2048,
- A fuera de las cuatro clases del cuadro.

En la primera exclusión se usa M(A)∼M(A+1) y luego un descenso de al menos dos exponentes. En la segunda se baja a A−3. En las cuatro clases se baja a A−14. Para todo exponente que queda, una reunión por el factor 729 necesita max(i,j)>A+33. El criterio todavía contiene infinitos exponentes y no proporciona sus relojes de éxito.

## Contraste y reproducción

[control_cimas.py](control_cimas.py) mantiene la relación entera y=3^d x+k entre los sitios y los intercambia si cambia el orden de los pesos. Ramifica según la paridad de x, que fija la de y. Descarta d>r o |k|≥3^r, una consecuencia más débil de las cotas anteriores. Al final invierte las paridades para recuperar el residuo. Una segunda comprobación compara los coeficientes y constantes afines de los 33 descensos posibles. La [salida](evidencia_cimas.txt) incluye los dos recuentos de estados y 494 pares de enteros originales hasta A=1025.

[comprobar_ocho.sh](comprobar_ocho.sh) recompone la cadena, consulta los axiomas y compara la evidencia. Lean 4.32.2 usa como máximo propext, Classical.choice y Quot.sound en los resultados indicados. Las listas exactas de los pasos 32 y 33 se evaluaron con decide +kernel.
