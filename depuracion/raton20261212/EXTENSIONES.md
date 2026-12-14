# Cuántas prolongaciones bastan para decidir una posición

[Un bit](FRECUENCIA_NUCLEO.md) · [Bloques y excepciones](BLOQUES_RAMA.md) · [El índice 12 y los descensos](DESCENSOS_DE_EXPONENTE.md) · [Control](control_extensiones.py) · [Salida](evidencia_extensiones.txt)

## La pregunta sobre exponentes

T divide al par entre dos y envía al impar a (3x+1)/2. No se detiene en 1. El paso cero está permitido y los dos relojes son independientes. Sea M(A)=2^A−1, A(n)=2n+13. Se conserva la pregunta anterior sobre **FaltaM**. Un índice n≥13 queda fuera de FaltaM si M(A(n)) y 729M(A(n)) se encuentran con ambos relojes a lo sumo A(n)+3+⌊log₂ n⌋.

Fije un índice n≥13 de FaltaM tal que A(n) satisfaga [Pendiente](RestoNucleo.lean). Para r entero positivo, h=128r y 2^h>n, forme los 2^h índices

    nⱼ = n + 2^(2h) + 2^h j,      0 ≤ j < 2^h.

Todos tienen piso del logaritmo binario igual a 2h. Cuente cuántos **quedan fuera** de FaltaM. No se pide Pendiente para los nⱼ.

**La llegada de todos los Mersenne positivos equivale a superar 2^(127r) aciertos para r arbitrariamente grande en cada n fijado como arriba.** Basta superar la fracción 2^(−r). [BloqueMersenne.criterio_mersenne](BloqueMersenne.lean). La condición que se exige en cada índice sigue abierta. El [criterio con todos los anteriores](DESCENSOS_DE_EXPONENTE.md) permite retirar también clases enteras por otros saltos.

## La misma pregunta para Collatz

Fije p≥1 y t(k)=3^p(6k+1)+1. Por ejemplo p=1 da 18k+4. [Resta729](PeriodoNucleo.lean) conserva k≥0 cuando t(k) y 729t(k) no se reúnen con ambos relojes hasta 1+⌊log₄(k+1)⌋. Para cada k conservado y 2^h>k use

    kⱼ = k + 2^(4h) + 2^h j,      0 ≤ j < 2^h,      h=128r.

En estos índices ⌊log₄(kⱼ+1)⌋=2h. **Collatz equivale a que más de 2^(127r) de los kⱼ queden fuera de Resta729 para r arbitrariamente grande en cada k conservado.** [BloqueFila.criterio_fila](BloqueFila.lean). Todas las cuentas usan la ley uniforme en j, sin ponderar por el valor de la semilla.

La [cota global](BLOQUES_RAMA.md) de excepciones por intervalo consecutivo no controla estas progresiones de paso 2^h. Aquí se fija primero un centro y se hace crecer la longitud de su prefijo binario.

## Qué se cuenta exactamente

Escriba sₕ(x) para el número de impares entre x y T^(h−1)(x). En la rama de cero use U(n)=(9^n−1)/8. En el otro problema use u=t(k)/2. Las parejas tras las subidas y divisiones iniciales son

| Problema | x | y | d | Pasos iniciales |
|---|---|---|---:|---:|
| Mersenne | U(n) | U(n+7)=3^14 x+597871 | 14 | A(n)+3 |
| Fila | u | 729u | 6 | 1 |

En la primera fila se empieza por el múltiplo de 729. Para cada par, todos los aciertos del bloque se cuentan tomando una sola vez cada w módulo 2^h y pidiendo

    T^(2h)(x+2^h w) = T^(2h)(y+2^h 3^d w),
    s₂ₕ(x+2^h w) = d+s₂ₕ(y+2^h 3^d w).

En efecto para la primera fila U(nⱼ)−U(n)=2^h w con w=9^n(9^(2^h(2^h+j))−1)/2^(h+3). La permutación de residuos de U módulo 2^(2h) da la de w módulo 2^h. En la segunda fila w=3^(p+1)(2^(3h)+j), de pendiente impar. El término alto de w se cancela bajo la igualdad de pesos. Las pruebas previas de sincronía a estos plazos permiten empezar con relojes libres. Véanse orden_libre, fisico, total, escala_fila y total_fila en los módulos enlazados.

Después de h pasos quedan a+3^P w y b+3^Q w, donde a=T^h(x), b=T^h(y), P=sₕ(x), Q=d+sₕ(y). Para k bits adicionales libres, sea C(k,P,Q,a,b) la cantidad de w entre 0 y 2^k−1 que al paso k igualan sitio y peso, sumando los pesos iniciales P,Q. La prueba anterior usa k=h. Los cálculos se pueden hacer en la pareja pequeña. Si se recorta x a sus bits bajos hay que reconstruir y=3^d x+B con el mismo recorte. Recortar ambos por separado pierde la igualdad de los términos altos.

## Una cota exponencial para cada prefijo

Para g=|P−Q| se cumple

    C(k,P,Q,a,b) / 2^k ≤ (145/144)^k (8/9)^g.

En un paso, los dos valores del bit libre invierten las dos paridades. El factor (9/8)^(P−Q) se mantiene si coinciden. En caso contrario se multiplica una vez por 9/8 y otra por 8/9. La media de los multiplicadores es a lo sumo 145/144. Al final cada éxito aporta uno. Se elige el orden de los dos miembros para que el factor inicial sea (8/9)^g. [CuentaExtensiones](CuentaExtensiones.lean) prueba la recurrencia y la desigualdad con enteros.

Con h=k=128r, si g≥14r hay a lo sumo 2^(127r) éxitos, pues 2·8^14·145^128<9^14·144^128. Por tanto superar el umbral fuerza g<14r. Como 9·14=126<128, al crecer r se absorbe el coste de los prefijos iniciales fijos y del ajuste d. Resultan las [desigualdades de frecuencia](FRECUENCIA_NUCLEO.md#una-separación-lineal) para alturas arbitrariamente grandes. En Mersenne basta la dirección desde M(A−14). Esta implicación no supone la llegada del centro mayor.

A la inversa, si ambos llegan, [continuaciones](VecinoRama.lean) produce después de cada h grande una clase w módulo 2^l, con l acotado para esa pareja, que funciona para toda continuación. Dos valores consecutivos del cociente muestran que coinciden las pendientes. Se tienen al menos 2^(h−l) éxitos, suficientes cuando r>l. [UmbralExtensiones](UmbralExtensiones.lean) formaliza ambas direcciones. Los números 128 y 127 facilitan la cuenta entera, sin pretensión de optimalidad.

## Cuántos prefijos no superan el umbral

Esta estimación tiene **prueba escrita**. Para h=128r cuente una vez cada centro 0≤n<2^h o 0≤k<2^h, sin filtros. Incluimos n=0 sólo en la aritmética de residuos. Sea Fₕ la cantidad con a lo sumo 2^(127r) éxitos. Para h suficientemente grande,

    Mersenne     (1−o(1)) 2^(3h/4) ≤ Fₕ ≤ O(2^((1−1/6000000)h)).
    Fila         (1−o(1)) 2^(5h/8) ≤ Fₕ ≤ O(2^((1−1/6000000)h)).

El centro se distribuye uniformemente en el bloque completo. En ambos casos x recorre los residuos módulo 2^h y y=3^d x+B también. Escriba

    T^h(x)=3^P x/2^h + R,       T^h(y)=3^Q x/2^h + S.

Los restos se obtienen aplicando las ramas afines de cada palabra a 0 y B, respectivamente. Son no negativos. En cada paso las dos prolongaciones del prefijo dan una paridad de cada tipo en cada camino, por la pendiente impar. Cada resto u pasa en media a u+1/4. Por tanto E[1+R+S]=1+B+h/2.

Ordene las dos salidas por peso, de menor a mayor, llamándolas a′ y b′. Al cancelar el término en x se obtiene

    |3^g a′−b′| + 3^g ≤ 3^g(1+R+S).

Si el lado derecho es ≤2^l, [CosteExtensiones.suficiente](CosteExtensiones.lean) da más de 2^(127r) éxitos siempre que 4g+6l+4<r. En efecto se pueden dirigir a lo sumo esos bits y dejar los restantes libres. Si g≤h/2048 y 1+R+S≤2^(h/8192), sirve l=⌈8g/5+h/8192⌉ por 3^5≤2^8. Entonces 4g+6l+4≤(13,6/2048+6/8192)h+10<h/128 para h suficientemente grande.

Por la media, el coste en proporción de exceder el segundo límite es ≤(1+B+h/2)2^(−h/8192). Para el primero, Q−P empieza en d y sus incrementos condicionales son cero o signos justos. El momento exponencial de cada incremento es ≤cosh λ≤exp(λ²/2), por las series. Multiplicando las cotas condicionales y eligiendo λ=(h/2048−d)/h para ambas colas, el coste es ≤2 exp(−(h/2048−d)²/(2h)). Esto da la cota indicada, ya que 2·2048²·ln 2<6000000. No se exige independencia entre caminos.

Para la cota inferior en Mersenne fije x≡0 módulo 2^(32r). El otro imita a 597871, que llega a 1 en 86 pasos con 42 impares. En la fila fije x≡−7 módulo 2^(48r). El ciclo −7,−10,−5 tiene dos impares en tres pasos y −5103 alcanza −1 en 36 pasos con 15 impares. En ambos casos Q−P al final de la parte fijada es 16r+O(1). En los bits restantes opera la misma estimación condicional, así que salvo proporción o(1) termina en al menos 14r. Se aplica el recorte exponencial anterior. En Mersenne, para r grande, los índices así obtenidos con n≥13 también cumplen Pendiente por ser múltiplos de cuatro. Un éxito antes del plazo antiguo se conservaría en todo el bloque, luego los centros que fallan el umbral tampoco pasaron ese plazo.

Esta cota de potencia se refiere a **una escala**. La equivalencia pide aciertos en escalas arbitrariamente grandes para un mismo entero. Sigue siendo posible en la estimación que algún centro positivo no supere nunca más el umbral. En particular, no se ha demostrado una cota de potencia para los Mersenne que no lleguen a 1.
