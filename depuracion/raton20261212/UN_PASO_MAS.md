# Lo que gana cada paso adicional del menor

[Lista pendiente](LISTA_FAMILIAS.md) · [Plazos de las 96 filas](RELOJ_MENOR.md) · [Parte formalizada](UnPasoMas.lean) · [Cálculo entero](un_paso_mas.py) · [Evidencia](evidencia_un_paso_mas.txt)

En la fila 27, el número **3046011** tiene 31729 menores en su misma fila. Éstas son las primeras reuniones según el permiso dado al menor.

| Máximo j | Menor a | Pasos i de 3046011 | Pasos j de a | Sitio |
|---:|---:|---:|---:|---:|
| 64 | 1335579 | 24 | 45 | 96488 |
| 65 | 2082075 | 18 | 65 | 228710 |

La criba del mayor corta en ⌊log₂ 3046011⌋=21. El paso extra del visitante permite tachar este caso. Entre todos los menores, incluso sin límite de reloj, sólo 2082075 llega a los primeros 22 sitios. Se comprobó cerrando cada órbita y se cotejaron los dos primeros encuentros por una búsqueda independiente acotada.

## Resultado

Sea T(n)=n/2 en pares y (3n+1)/2 en impares. Para r entre 1 y 96 fijar Fᵣ(k)=r+96k, k≥0. Para cada m=Fᵣ(k), k≥1, escribir Hⱼ(m) para el menor i≥0 en que el sitio Tⁱ(m) recibe algún a=Fᵣ(l), l<k, en **a lo sumo** j pasos de a. El mínimo vacío es infinito. Denotar por Eᵣ(J) los m con Hⱼ(m)>⌊log₂ m⌋, tomando j=J.

Para cada entero **J≥35**, existen un entero fijo I y constantes positivas c,C, dependientes sólo de r,J. Para todo M entero suficientemente grande, con δ la entropía binaria de log₃ 2,

    c M^δ/(log M)^(3/2)
      ≤ #{m∈Fᵣ∩[M,2M) : H_J(m)>⌊log₂ m⌋,  H_(J+1)(m)=I}
      ≤ #((Eᵣ(J) ∖ Eᵣ(J+1)) ∩ [M,2M))
      ≤ C M^δ/(log M)^(3/2).

En la primera cuenta se omite la cabecera. Por tanto **cada** paso ganado por el menor retira una proporción positiva de los pendientes en toda escala suficientemente grande. La proporción puede depender de J. También queda una proporción positiva, aplicando el resultado a J+1. El argumento no da una proporción uniforme al aumentar J.

Es compatible con el [óptimo 64 de la fila 27](RELOJ_MENOR.md). Con 64 basta dejar que el mayor que llega al 1 espere. Aquí se quiere adelantar su primera reunión. La prueba de la separación de plazos prescinde de la llegada al 1.

## Prueba

### Cuánto puede subir un visitante de la fila

Poner p=T⁵(r), s el número de salidas impares entre las cinco primeras, g=1+s. Tenemos

    T⁵(Fᵣ(k))=p+3ᵍk,      B=(3/2)^(J−5)·3ˢ/32.

En efecto, la pendiente inicial es 3ˢ/32. Además T(x)+1≤(3/2)(x+1). Como B>(3/2)⁴ para J≥35 incluso con s=0, todos los visitantes a<m de Fᵣ satisfacen

    Tʲ(a) ≤ Bm+O(1)           si j≤J,
    Tʲ(a) ≤ (3/2)Bm+O(1)     si j≤J+1.                         (1)

Para j≥5 se aplica la desigualdad después de las cinco salidas de la fila y para j<5 directamente. Los aditivos son uniformes a r,J fijos. El siguiente objetivo es llegar desde m a un sitio y con pendiente estrictamente entre B y (3/2)B. El visitante de J+1 pasos aprovechará todas sus salidas posteriores a la quinta como impares.

### Decidir primero las cifras ternarias

Poner d=J−4, de modo que 5+d=J+1. Para que y reciba la visita deseada basta que y+1 sea divisible por 3ᵈ y que

    w = 2ᵈ(y+1)/3ᵈ−1 ≡ p mod 3ᵍ.                               (2)

Una vez w≥p, se toma a=Fᵣ((w−p)/3ᵍ). Cinco pasos llegan a w y los siguientes d, todos impares, a y.

### Llegar al resto de y por bloques breves

Poner N=d+g. La condición (2) fija el resto

    y ≡ (p+1)·3ᵈ·2^(−d)−1 mod 3ᴺ.

En particular y≡2 mod 3. Desde cualquier representante positivo y₀ del resto, retroceder N−1 veces mediante los siguientes bloques. Para el destino actual v escoger q por su resto módulo 9.

| v mod 9 | 2 | 5 | 8 |
|---|---:|---:|---:|
| q | 2 | 4 | 6 |

Cada bloque invierte q divisiones y una salida impar. El nuevo valor es (2^(q+1)v−1)/3, positivo, impar y otra vez 2 módulo tres. La tabla se comprueba sustituyendo los tres restos. Al avanzar, el bloque consta de una salida impar y q pares. Sean x₀ el inicio obtenido y b el largo total. La [identidad formal](UnPasoMas.lean) da

    3(N−1) ≤ b ≤ 7(N−1),     x₀≡2 mod 3,
    Tᵇ(x₀+3·2ᵇk) = y₀+3ᴺk     para k≥0.

En particular **basta** llegar a un x grande que sea 2 módulo tres e imponer las b paridades de estos bloques. Las paridades fijan x módulo 2ᵇ y por tanto x=x₀+3·2ᵇk por el teorema chino. La pendiente inversa total G verifica

    (8/3)^(N−1) ≤ G = 2ᵇ/3^(N−1) ≤ (128/3)^(N−1) < (3/2)^(10(N−1)).

En cualquier punto anterior al último dentro de los bloques, el valor es al menos el doble del final, para valores iniciales grandes. Al retroceder la primera división duplica. Cada bloque inverso completo multiplica al menos por dos, pues (8v−1)/3≥2v para v≥1. Las divisiones parciales en sentido inverso sólo aumentan el valor.

### Ajustar el tamaño sin perder la protección inicial

Tomar L fijo con 2^(L−1)≥4·3^(J+2), U=2(3/2)^(J+1) y R=2ᴸU. Usar el [comienzo fijo](LISTA_FAMILIAS.md#plazo-común-en-un-intervalo) con presupuesto J+1 y margen 1. Se dispone de una clase de m en la fila, protegida de cualquier visitante menor con j≤J+1 hasta el final de ese comienzo para todo m grande. Su pendiente final es >R.

Recortar el comienzo en el primer instante t en que la pendiente P de z=Tᵗ(m) supera 32U. Así 32U<P≤48U. Se puede conservar el mismo resto ternario módulo 3^(J+2) y sólo las t primeras paridades. En efecto, hasta t−5 las cinco cifras binarias de reserva bastan para que toda inversión de hasta J+1 mantenga su legalidad y su fila, según el argumento del comienzo fijo. Una desigualdad afín eventual se conserva porque valía en una subclase infinita. En los cinco últimos pasos la pendiente es al menos P/(3/2)⁵>U y la exclusión es automática. El tamaño de U garantiza t>5.

Elegir el menor u≥1 con P(3/2)ᵘ/G>B. Se tiene P/B≤48U/B≤34992 y G≥(8/3)^31>34992. Como P>B, basta u≤10(N−1). Entonces

    B < λ = P(3/2)ᵘ/G < (3/2)B.                               (3)

Por minimalidad de u se tiene la cota superior no estricta. La igualdad es imposible. P es una potencia de tres dividida por 2ᵗ y los denominadores reducidos serían 2^(t+u+b) y 2^(J+1). Se tiene b≥3(N−1)>J+1.

Imponer las u salidas impares y después las b paridades construidas. Cualquier extensión binaria es posible porque cada palabra de paridades de largo n fija exactamente un resto módulo 2ⁿ. Por el teorema chino se conserva el resto ternario inicial. La última salida impar de la subida deja un x congruente con 2 módulo tres, como se necesitaba. Durante la subida el valor crece desde z. En los bloques hasta el penúltimo sitio, cada valor es ≥2y, con y=λm+O(1). Por (1) y (3) no hay reunión con j≤J+1 antes de

    I=t+u+b ≤ t+17(N−1).

En I sigue siendo imposible con j≤J. Por (2) sí se construye un a de la fila con j=J+1. Para m grande es positivo y estrictamente menor, pues

    a = (96/3ᵍ)·(2/3)ᵈ y + O(1) = [λ/((3/2)B)] m + O(1).

Esto demuestra H_(J+1)(m)=I y H_J(m)>I en una clase fija.

### Proteger el reloj J hasta el corte de la lista

Tras y imponer un número fijo de salidas impares para que la pendiente vuelva a superar R. Durante esa subida vale la exclusión con J por (1) y (3). Sea t′ el largo total fijado. Para h=⌊log₂ M⌋+1 y M grande, quedan h−L−t′ posiciones hasta el tramo final de L pasos. Elegir en ellas cualquier palabra cuyas pendientes parciales sean ≥1. Aun si las L últimas salidas son todas pares, cada sitio después de t′ es ≥Rm/2ᴸ y queda protegido por (1).

La [cuenta por rotaciones y restos](LISTA_FAMILIAS.md#plazo-común-en-un-intervalo) da al menos c M^δ/(log M)^(3/2) valores de m en [M,2M). En detalle, con n=h−L−t′ hay al menos c₀·2^(δn)/(n+1)^(3/2) palabras. Cada una especifica una clase distinta módulo 2^(h−L)3^(J+2)≤M/4. Como I≤⌊log₂ m⌋≤h para M suficientemente grande, todos pasan de pendientes a resueltos exactamente al incrementar J en uno. La cota superior es la de la lista original. Esto completa la prueba.

## Verificación y límite práctico

[Lean](UnPasoMas.lean) verifica la identidad de los cinco pasos, el visitante por racha impar, la envolvente entera y la construcción de la progresión por bloques para cualquier largo. La protección inicial, los ajustes de pendientes y el recuento tienen prueba escrita. El [control](un_paso_mas.py) reconstruye físicamente los visitantes y los bloques de las 96 filas para cada uno de J=35,64,68,128.

Para r=27 y J=64 hay 64 bloques con 25, 20 y 19 de los tres tipos. Suman 308 pasos. Incluida la subida, I−t≤948. En este argumento general la longitud t es existencial. Para esta fila y este plazo, una [construcción explícita](FAMILIA_726.md) obtiene I=726. El ejemplo de 3046011 se verificó por separado y no se presupone que pertenezca a la clase construida.

```sh
python3 -B un_paso_mas.py --menor 128 --tope 600
lean UnPasoMas.lean
```

Para Lean 4.32.2 se emplean los módulos del [mapa](MAPA_FAMILIAS.md#reproducción) en LEAN_PATH.
